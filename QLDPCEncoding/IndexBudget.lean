import QLDPCEncoding.TreeOffsets
import QLDPCEncoding.ClassAccess
import QLDPCEncoding.PassScale
import QLDPCEncoding.TaskCache
import QLDPCEncoding.ResidualVariables
import QLDPCEncoding.TerminalForest

namespace QLDPCEncoding.AdditiveFFT
open EvalTree

def prefixPlan (m L B k q : ℕ) : ℕ → {K : Type} → [Fintype K] → [DecidableEq K] →
    (t : K → Task) → (o : VisitOrder K) → VisitIndex o → ℕ
  | 0, _, _, _, _, _, _ => 0
  | r+1, _, _, _, t, o, u =>
    stagePrefixVisits m L B t o u +
      match indexedLevel m L B k q t o u u.labels with
      | none => 0
      | some z => prefixPlan m L B k q r z.1.next.task z.1.next.order z.2

variable {K : Type} [Fintype K] [DecidableEq K] {m L B k q : ℕ} {D : ℝ}

theorem prefixPlan_le (s : Settings m L B q D) (hk : D = (m:ℝ)/2-k)
    (r : ℕ) (t : K → Task) (o : VisitOrder K) (u : VisitIndex o)
    (h : ∀ i, Ready m L B q r D (t i)) :
    prefixPlan m L B k q r t o u ≤ (B+1)*cachePlan m L B k q r t o u := by
  induction r generalizing K with
  | zero => simp [prefixPlan,cachePlan]
  | succ r ih =>
    obtain ⟨a,W,P,A,hl,_⟩ := compileLevel_spec o s hk h
    change compileLevel m L B k q t o = some (checkedLevel a o W P A) at hl
    rw [prefixPlan,cachePlan,mul_add]
    apply Nat.add_le_add (stagePrefixVisits_le o u a)
    split
    · exact Nat.zero_le _
    rename_i z hz
    rw [hz]
    have he := (indexedLevel_eq m L B k q t o u).trans hl
    rw [hz,Option.map_some] at he
    rcases z with ⟨c,v⟩
    obtain rfl : c = checkedLevel a o W P A := Option.some.inj he
    exact ih _ (nextOrder a o) v (familyReady a h)

def indexWidth (m : ℕ) := 25*m+3

theorem indexWidth_spec (s : Settings m L B q D) (hk : D = (m:ℝ)/2-k) (hb : B ≤ m)
    (r : ℕ) (t : K → Task) (o : VisitOrder K) (u : VisitIndex o)
    (h : ∀ i, Ready m L B q r D (t i)) (hv : volume t ≤ 2^m) :
    cachePlan m L B k q r t o u < 2^indexWidth m := by
  apply lt_of_le_of_lt (cacheRows_bound s hk r t o u h)
  apply lt_of_le_of_lt (Nat.mul_le_mul_left _ hv)
  apply lt_of_lt_of_le (b := 2^(m+3+m)) _ (Nat.pow_le_pow_right (by decide)
    (by unfold indexWidth; omega))
  rw [pow_add,pow_add]
  exact Nat.mul_lt_mul_of_pos_right (by have := Nat.lt_two_pow_self (n := m); omega)
    (by positivity)

def indexWork (m L B k q : ℕ) : ℕ → {K : Type} → [Fintype K] → [DecidableEq K] →
    (t : K → Task) → (o : VisitOrder K) → VisitIndex o → ℕ
  | 0, _, _, _, _, _, _ => 0
  | r+1, _, _, _, t, o, u =>
    stageOffsetCost m L B (indexWidth m) t o u +
      match indexedLevel m L B k q t o u u.labels with
      | none => 0
      | some z => indexWork m L B k q r z.1.next.task z.1.next.order z.2

theorem indexWork_count (m L B k q r : ℕ) (t : K → Task) (o : VisitOrder K) (u : VisitIndex o) :
    indexWork m L B k q r t o u ≤
      (prefixPlan m L B k q r t o u*5 + cachePlan m L B k q r t o u*4)*tableRate (indexWidth m) := by
  induction r generalizing K with
  | zero => exact Nat.zero_le _
  | succ r ih =>
    rw [indexWork,prefixPlan,cachePlan]
    have hs := stageOffsetCost_le m L B (w := indexWidth m) (by unfold indexWidth; omega) t o u
    cases he : indexedLevel m L B k q t o u u.labels with
    | none => simpa using hs
    | some z =>
      dsimp only
      nlinarith only [hs,ih z.1.next.task z.1.next.order z.2]

theorem indexWork_le (s : Settings m L B q D) (hk : D = (m:ℝ)/2-k) (hb : B ≤ m)
    (r : ℕ) (t : K → Task) (o : VisitOrder K) (u : VisitIndex o)
    (h : ∀ i, Ready m L B q r D (t i)) :
    indexWork m L B k q r t o u ≤ volume t * (5*(m+1)+4)*(2*m+1)*tableRate (indexWidth m) := by
  have hc := cacheRows_bound s hk r t o u h
  have hp := prefixPlan_le s hk r t o u h
  apply (indexWork_count m L B k q r t o u).trans
  apply Nat.mul_le_mul_right
  refine le_trans (Nat.add_le_add (Nat.mul_le_mul_right 5 (hp.trans
    (Nat.mul_le_mul (Nat.succ_le_succ hb) hc))) (Nat.mul_le_mul_right 4 hc)) ?_
  calc
    _ = volume t * (5*(m+1)+4)*(2*B+1) := by simp only [Nat.succ_eq_add_one]; ring
    _ ≤ _ := by gcongr

/-- Reserve degree tables, a class cache and a residual variable table for each visited node, even for leaves. -/
def directoryWork (m L B k q r : ℕ) (t : K → Task) (o : VisitOrder K) (u : VisitIndex o) :=
  indexWork m L B k q r t o u + cachePlan m L B k q r t o u * (classAccess L + variableWork m + degreeBudget L) +
    passPlan m L B k q r t o u * m^39 + TaskTape.planWork m L B k q r t o u

theorem directoryWork_le (s : Settings m L B q D) (hk : D = (m:ℝ)/2-k)
    (hB : B ≤ m) (hL : L ≤ m) (hm : 4 ≤ m) (hl : L = Nat.clog 2 (m+2))
    (r : ℕ) (t : K → Task) (o : VisitOrder K) (u : VisitIndex o)
    (h : ∀ i, Ready m L B q r D (t i)) :
    directoryWork m L B k q r t o u ≤ volume t*m^95 := by
  have he := indexWork_le s hk hB r t o u h
  rw [indexWidth] at he
  have ha : 5*(m+1)+4 ≤ 8*m := by omega
  have hc : 2*m+1 ≤ 3*m := by omega
  have hd : tableRate (25*m+3) ≤ 3000*m^2 := by
    unfold tableRate
    nlinarith [Nat.mul_le_mul_left m hm]
  have hi : indexWork m L B k q r t o u ≤ volume t * (72000*m^4) := calc
    _ ≤ volume t*(8*m)*(3*m)*(3000*m^2) := he.trans (by gcongr)
    _ = _ := by ring
  have hb := cacheRows_bound s hk r t o u h
  have hh : cachePlan m L B k q r t o u * (classAccess L + variableWork m + degreeBudget L) ≤ volume t * (9*m^34) := by
    apply (Nat.mul_le_mul (hb.trans (Nat.mul_le_mul_right _ (by omega : 2*B+1 ≤ 3*m)))
      (Nat.add_le_add (Nat.add_le_add
        ((classAccess_le hL hm).trans (Nat.pow_le_pow_right (by omega) (by decide : 16 ≤ 33)))
        ((variableWork_le hm).trans (Nat.pow_le_pow_right (by omega) (by decide : 6 ≤ 33))))
        (degreeBudget_le hm hl hL))).trans_eq
    ring
  have ht : passPlan m L B k q r t o u * m^39 ≤ volume t * m^59 := by
    have hp := (passPlan_le s hk r t o u h).trans (Nat.mul_le_mul_right _ (passFactor_le hL hB hm))
    exact (Nat.mul_le_mul_right _ hp).trans_eq (by rw [mul_comm (m^20),mul_assoc,← pow_add])
  have hn : TaskTape.planWork m L B k q r t o u ≤ volume t * (3*m^41) := by
    apply ((TaskTape.plan_spec s hk hl r t o u h).2).trans
    apply (Nat.mul_le_mul_right _ (hb.trans
      (Nat.mul_le_mul_right _ (by omega : 2*B+1 ≤ 3*m)))).trans_eq
    ring
  apply (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add hi hh) ht) hn).trans
  rw [← mul_add,← mul_add,← mul_add]
  apply Nat.mul_le_mul_left
  calc
    _ ≤ 72013*m^59 := by
      have := Nat.pow_le_pow_right (n := m) (by omega) (by decide : 4 ≤ 59)
      have := Nat.pow_le_pow_right (n := m) (by omega) (by decide : 34 ≤ 59)
      have := Nat.pow_le_pow_right (n := m) (by omega) (by decide : 41 ≤ 59)
      omega
    _ ≤ m^9*m^59 := Nat.mul_le_mul_right _ ((by decide : 72013 ≤ 4^9).trans (Nat.pow_le_pow_left hm _))
    _ ≤ _ := by rw [← pow_add]; exact Nat.pow_le_pow_right (by omega) (by decide)

theorem indexedGeneration (o : VisitOrder K) (u : VisitIndex o)
    (s : Settings m L B q D) (hb : B*L^3 ≤ m) (hk : D = (m:ℝ)/2-k)
    (hm : 4 ≤ m) (hl : L = Nat.clog 2 (m+2))
    (t : K → Task) (h : ∀ i, Ready m L B q L D (t i)) (hq : volume t = q) :
    forestWork s L t h + (emitTerminal m (planIntervals m L B k q L (o.items.map (codeOf t))).terminal).work +
      packingWork s k L o t h + directoryWork m L B k q L t o u + (L*m^39 + L*(q*m^70)) ≤ 25*q*m^96 := by
  have hL := s.hl
  have hB : B ≤ m := (Nat.le_mul_of_pos_right _ (by positivity : 0 < L^3)).trans hb
  have hLm : L ≤ m := by
    have hlm := Nat.le_mul_of_pos_left (L^3) (positiveB s)
    exact (Nat.le_self_pow (by decide : 3 ≠ 0) L).trans (hlm.trans hb)
  have hf := directoryWork_le s hk hB hLm hm hl L t o u h
  rw [hq] at hf
  have he : L*(q*m^70) ≤ q*m^94 := by
    rw [mul_left_comm,← one_mul L]
    apply Nat.mul_le_mul_left
    rw [one_mul]
    apply (Nat.mul_le_mul_right _ hLm).trans
    rw [← pow_succ']
    exact Nat.pow_le_pow_right (by omega) (by decide)
  have hx : L*m^39 ≤ L*(q*m^70) :=
    Nat.mul_le_mul_left _ ((Nat.pow_le_pow_right (by omega : 0 < m)
      (by decide : 39 ≤ 70)).trans (Nat.le_mul_of_pos_left _ s.hq))
  have hu : L*m^39 + L*(q*m^70) ≤ q*m^95 := by
    apply (Nat.add_le_add (hx.trans he) he).trans
    rw [← mul_add,← two_mul]
    exact Nat.mul_le_mul_left _ ((Nat.mul_le_mul_right _ (by omega : 2 ≤ m)).trans_eq
      (pow_succ' m 94).symm)
  have hp : q*m^95 + q*m^95 ≤ q*m^96 := by
    rw [← mul_add,← two_mul]
    exact Nat.mul_le_mul_left _ ((Nat.mul_le_mul_right _ (by omega : 2 ≤ m)).trans_eq
      (pow_succ' m 95).symm)
  rw [add_assoc]
  exact (Nat.add_le_add (localGeneration o s hb k hm hl t h hq)
    ((Nat.add_le_add hf hu).trans hp)).trans_eq (by ring)

end QLDPCEncoding.AdditiveFFT
