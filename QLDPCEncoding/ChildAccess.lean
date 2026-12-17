import QLDPCEncoding.SectionListing
import QLDPCEncoding.TreeCache

namespace QLDPCEncoding.AdditiveFFT
open EvalTree Finset

variable {m L : ℕ} {D : ℝ} {t : Task}

theorem Request.labelCount {U R : Type} [Fintype U] [Fintype R] [DecidableEq U] [DecidableEq R]
    {r p : ℕ} (q : Request U R r p) (hr : Fintype.card R ≤ 2^p) :
    Fintype.card q.labels.carrier ≤ 2^p := by
  cases q with
  | leaf => exact hr
  | more s =>
    change Fintype.card (s.shared.carrier ⊕ R) ≤ _
    rw [Fintype.card_sum]
    exact s.source.fits

theorem Transition.visit_length (s : Transition t m L D) :
    s.visit.items.length ≤ (10*L+1)*2^(10*L+1) := by
  rw [visitLength,← Fintype.card_congr s.indices]
  unfold NodeKey
  rw [Fintype.card_sigma]
  let p := 10*L
  apply le_trans (b := ∑ _i : Fin (min p t.cap+1), 2^(p+1))
  · apply sum_le_sum
    intro i _
    let c := s.groups (degreeCast p t.cap i)
    have hv := degreeCount (k := t.cap) i
    let rows := (finCongr hv.symm).trans c.order.rows
    have he := c.request.laneOrder c.planned (Fintype.card_fin _) hv rows
    erw [Fintype.card_congr he]
    apply Request.labelCount
    rw [hv]
    exact (Nat.choose_le_two_pow _ _).trans (Nat.pow_le_pow_right (by decide) (by omega))
  · rw [sum_const,card_univ,Fintype.card_fin,smul_eq_mul]
    exact Nat.mul_le_mul_right _ (Nat.succ_le_succ (min_le_left _ _))

theorem Transition.visit_polynomial (s : Transition t m L D)
    (hm : 4 ≤ m) (hl : L = Nat.clog 2 (m+2)) (hL : L ≤ m) :
    s.visit.items.length ≤ m^25 := by
  have hn : 10*L+1 ≤ m^3 := by
    have := Nat.mul_le_mul_right m (Nat.pow_le_pow_left hm 2)
    rw [pow_succ]
    omega
  have hp := sectionDimension hm hl
  exact s.visit_length.trans ((Nat.mul_le_mul hn (by omega : 2^(10*L+1) ≤ m^22)).trans_eq
    (by rw [← pow_add]))

theorem Transition.local_rank (s : Transition t m L D)
    (hm : 4 ≤ m) (hl : L = Nat.clog 2 (m+2)) (hL : L ≤ m)
    (i : s.labels.carrier) :
    (VisitIndex.localIndex s.visit).rank i < m^25 := by
  rw [VisitIndex.eq_position]
  exact (List.idxOf_lt_length_iff.mpr (s.visit.all i)).trans_le (s.visit_polynomial hm hl hL)

end QLDPCEncoding.AdditiveFFT
