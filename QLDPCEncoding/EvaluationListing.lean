import QLDPCEncoding.EvaluationParameters

namespace QLDPCEncoding.AdditiveFFT.EvalTree
open Finset
noncomputable section

variable {m L B q n r : ℕ} {D : ℝ} {t : Task}

/-- One visit per degree class and suffix, including absent masks.
A terminal evaluation scans every table entry. -/
def localVisits (L : ℕ) (t : Task) := (10*L+1)*2^(t.dim-10*L)

theorem maskScan (a : EvalTree m L D t n) (hl : L ≤ m) :
    a.internal (localVisits L) ≤ (10*m+1)*a.internal Task.volume := by
  induction a with
  | leaf t => simp [internal]
  | @split t n s cs ih =>
    rw [internal,internal,mul_add,mul_sum]
    refine Nat.add_le_add ?_ (sum_le_sum fun i _ => ih i)
    unfold localVisits Task.volume
    exact Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right (by decide) (Nat.sub_le _ _))

theorem intervalVisits (a : EvalTree m L D t B) (s : Settings m L B q D) :
    a.internal (localVisits L) ≤ (10*m+1)*B*t.volume := by
  have h₁ := a.internalVolume
  have h₂ := mul_le_mul_of_nonneg_right s.hb (Nat.cast_nonneg t.volume)
  have h : (a.internal Task.volume : ℝ) ≤ B*(t.volume : ℝ) := by
    apply le_of_mul_le_mul_left _ s.pos
    linarith [mul_nonneg s.pos.le (Nat.cast_nonneg (a.internal Task.volume) : (0:ℝ) ≤ _)]
  rw [mul_assoc]
  exact (a.maskScan s.hL).trans (Nat.mul_le_mul_left _ (by exact_mod_cast h))

variable {K : Type} [Fintype K] [DecidableEq K]

/-- The charge follows the same choice of forests and interval boundaries as
`compileForest_spec`. Early terminal tasks are included again at the next boundary. -/
def visits (s : Settings m L B q D) (r : ℕ) {J : Type} [Fintype J] [DecidableEq J] (t : J → Task)
    (h : ∀ i, Ready m L B q r D (t i)) : ℕ :=
  match r with
  | 0 => volume t
  | r+1 =>
    let a := fun i => Classical.choice (growTree s.hpow s.hd B (t i) (h i).1
      (h i).first.1 (h i).first.2)
    (∑ i, (a i).internal (localVisits L)) + visits s r _ (familyReady a h)

theorem visits_le (s : Settings m L B q D) (r : ℕ) (t : K → Task)
    (h : ∀ i, Ready m L B q r D (t i)) :
    visits s r t h ≤ (1+2*((10*m+1)*B))*volume t := by
  induction r generalizing K with
  | zero =>
    rw [visits]
    exact Nat.le_mul_of_pos_left _ (Nat.add_pos_left Nat.one_pos _)
  | succ r ih =>
    let a := fun i => Classical.choice (growTree s.hpow s.hd B (t i) (h i).1
      (h i).first.1 (h i).first.2)
    have hu : (∑ i, (a i).internal (localVisits L)) ≤ (10*m+1)*B*volume t := by
      unfold volume
      rw [mul_sum]
      exact sum_le_sum (fun i _ => intervalVisits (a i) s)
    rw [visits]
    apply (Nat.add_le_add hu (ih _ (familyReady a h))).trans
    have hs := familyShrink a s h
    have hh := Nat.mul_le_mul_left ((10*m+1)*B) hs
    nlinarith only [hh,hs,Nat.zero_le (volume (nextFamily a).task)]

theorem listingBound (s : Settings m L B q D) (hb : B*L^3 ≤ m)
    (t : K → Task) (h : ∀ i, Ready m L B q L D (t i)) (hq : volume t = q)
    (p : ℕ) : visits s L t h * m^p ≤ 23*q*m^(p+2) := by
  have hm := s.hm
  have hl := s.hl
  have hB : B ≤ m := (Nat.le_mul_of_pos_right _ (by positivity : 0 < L^3)).trans hb
  have hu : 1+2*((10*m+1)*B) ≤ 23*m^2 := by
    nlinarith only [hm,Nat.mul_le_mul_left (10*m+1) hB]
  have hv := visits_le s L t h
  rw [hq] at hv
  exact (Nat.mul_le_mul_right _ (hv.trans (Nat.mul_le_mul_right q hu))).trans_eq
    (by rw [pow_add]; ring)

end
end QLDPCEncoding.AdditiveFFT.EvalTree
