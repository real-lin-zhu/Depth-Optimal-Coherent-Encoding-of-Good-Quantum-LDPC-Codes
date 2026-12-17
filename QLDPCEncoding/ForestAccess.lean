import QLDPCEncoding.ForestSpace
import QLDPCEncoding.TreeAccess
import QLDPCEncoding.OutputQuery

namespace QLDPCEncoding.AdditiveFFT
open EvalTree VisitIndex

variable {K : Type} [Fintype K] [DecidableEq K] {m L B k n : ℕ} {D : ℝ}

def VisitIndex.Access.relabel {o : VisitOrder K} {u : VisitIndex o} {w : ℕ} (a : Access u n w)
    (v : VisitIndex o) : Access v n w :=
  ⟨a.binary.relabel v,a.get,fun i => ⟨(a.spec i).1.trans ((u.eq_position i).trans (v.eq_position i).symm),
    (a.spec i).2⟩⟩

theorem frontierAccess {t : Task} (a : EvalTree m L D t B)
    (hm : 4 ≤ m) (hl : L = Nat.clog 2 (m+2)) (hL : L ≤ m) :
    Nonempty (Access (localIndex a.frontierOrder) (pathReads m B) (rankWidth m)) := by
  obtain ⟨c,_,he⟩ := a.buildTree_spec
  obtain ⟨r⟩ := he.access hm hl hL
  have hr : Nonempty (Access (localIndex c.frontier.order) (pathReads m B) (rankWidth m)) :=
    ⟨r.relabel _⟩
  rw [he.frontier] at hr
  exact hr

theorem accessNext {t : K → Task} (a : ∀ i, EvalTree m L D (t i) B)
    (hm : 4 ≤ m) (hl : L = Nat.clog 2 (m+2)) (hL : L ≤ m) (hb : B ≤ m)
    {o : VisitOrder K} {u : VisitIndex o} (r : Access u n (rankWidth m)) (hv : volume t ≤ 2^m)
    (v : VisitIndex (nextOrder a o)) :
    Nonempty (Access v (n+m^28) (rankWidth m)) := by
  let f := fun i => Classical.choice (frontierAccess (a i) hm hl hL)
  let z := r.joined (p := fun i => (a i).frontierOrder)
    (b := fun i => localIndex (a i).frontierOrder) f (by unfold rankWidth; omega) (by
      rw [visitLength]
      exact ((rootsBound t).trans hv).trans
        (Nat.pow_le_pow_right (by decide) (by unfold rankWidth; omega)))
  have := pathReads_le hm hb
  exact ⟨(z.increase (extra := n+m^28) (by omega)).relabel v⟩

def pricedAccess (m : ℕ) (t : K → Task) {o : VisitOrder K} (u : VisitIndex o) :=
  ∃ a : Access u (m^31) (rankWidth m), (∀ i,
    (a.binary.path i).run.value = TailEvaluation.digits (rankWidth m) (u.rank i) ∧
    (a.binary.path i).run.work ≤ m^39) ∧
    ∀ x : FamilyOut t,
      let mask := TailEvaluation.digits (m+1) ((VisitIndex.masks (t x.1).order).rank x.2)
      let z := outputQuery m (outputTables t o m).value (a.binary.path x.1) mask
      z.value = TailEvaluation.digits (m+1) (outputNumber t o u x).val ∧ z.work ≤ m^39

theorem pricedAccess_of_bound (hm : 4 ≤ m) {t : K → Task} (hv : volume t ≤ 2^m)
    {o : VisitOrder K} {u : VisitIndex o}
    (a : Access u (m^31) (rankWidth m)) : pricedAccess m t u := by
  have ht : queryRate (rankWidth m) ≤ 1024*m^2 := by
    unfold queryRate rankWidth
    nlinarith [Nat.mul_le_mul_left m hm]
  have hr : queryRate (rankWidth m) ≤ m^7 := by
    apply ht.trans
    rw [show m^7 = m^5*m^2 from pow_add m 5 2]
    exact Nat.mul_le_mul_right _ ((by decide : 1024 ≤ 4^5).trans (Nat.pow_le_pow_left hm _))
  have hx : m^31*queryRate (rankWidth m) ≤ m^38 :=
    (Nat.mul_le_mul_left _ hr).trans_eq (pow_add m 31 7).symm
  have hy : 2*(m+1)+queryRate (m+1) ≤ queryRate (rankWidth m) := by
    unfold queryRate rankWidth
    nlinarith
  have hz := (hy.trans hr).trans (Nat.pow_le_pow_right (by omega) (by decide : 7 ≤ 38))
  have hp : m^38+m^38 ≤ m^39 := by
    rw [← two_mul,show m^39 = m^38*m from pow_succ m 38,mul_comm]
    exact Nat.mul_le_mul_left _ (by omega)
  refine ⟨a,fun i => ⟨(a.binary.spec i).1,(a.binary.spec i).2.trans (by omega)⟩,?_⟩
  intro x
  obtain ⟨he,hc⟩ := outputQuery_spec t o a.binary (by unfold rankWidth; omega) hv x
  exact ⟨he,hc.trans (by omega)⟩

end QLDPCEncoding.AdditiveFFT
