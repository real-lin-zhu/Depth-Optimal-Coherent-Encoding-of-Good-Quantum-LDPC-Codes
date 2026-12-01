import QLDPCEncoding.Thermalization
import Mathlib.Probability.Distributions.Poisson.Basic

/-!
# Finite continuous-time first exit by uniformization

The process takes a Poisson number of steps at the clock rate. Its
survival recurrence retains precisely the paths that stay in the ball.
Detailed balance bounds the mass reaching the boundary at each step.
-/

namespace QLDPCEncoding

open scoped NNReal

noncomputable section

structure FiniteTransitionKernel (State : Type) [Fintype State] where
  transition : State → State → ℝ
  nonneg : ∀ x y, 0 ≤ transition x y
  rowSum : ∀ x, ∑ y, transition x y = 1

namespace FiniteTransitionKernel

variable {State : Type} [Fintype State] [DecidableEq State] (K : FiniteTransitionKernel State)

/-- The mass before the final membership test, retaining only paths
whose earlier positions all belong to `ball`. -/
def survivingMass (K : FiniteTransitionKernel State) (ball : Finset State) (start : State) : ℕ → State → ℝ
  | 0, y => if y = start then 1 else 0
  | n + 1, y => ∑ x ∈ ball, survivingMass K ball start n x * K.transition x y

def survival (ball : Finset State) (start : State) (n : ℕ) : ℝ :=
  ∑ y ∈ ball, K.survivingMass ball start n y

def exitAtSteps (ball : Finset State) (start : State) (n : ℕ) : ℝ := 1 - K.survival ball start n

private theorem survivingMass_nonneg (ball : Finset State) (start : State) (n : ℕ) (y : State) :
    0 ≤ K.survivingMass ball start n y := by
  induction n generalizing y with
  | zero => simp only [survivingMass]; split <;> norm_num
  | succ n ih => exact Finset.sum_nonneg fun x _ => mul_nonneg (ih x) (K.nonneg x y)

private theorem sum_transition_le_one (ball : Finset State) (x : State) : ∑ y ∈ ball, K.transition x y ≤ 1 := by
  rw [← K.rowSum x]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => K.nonneg _ _)

private theorem survivingMass_le_ratio (ball : Finset State) (π : State → ℝ) (start : State)
    (hstart : 0 < π start) (hπ : ∀ y, 0 ≤ π y)
    (hbal : ∀ x y, π x * K.transition x y = π y * K.transition y x) (n : ℕ) (y : State) :
    K.survivingMass ball start n y ≤ π y / π start := by
  induction n generalizing y with
  | zero =>
    by_cases hy : y = start
    · simp [survivingMass, hy, hstart.ne']
    · simpa [survivingMass, hy] using div_nonneg (hπ y) hstart.le
  | succ n ih =>
    change (∑ x ∈ ball, K.survivingMass ball start n x * K.transition x y) ≤ _
    calc
      _ ≤ ∑ x ∈ ball, (π y / π start) * K.transition y x := by
        apply Finset.sum_le_sum
        intro x _
        calc
          _ ≤ (π x / π start) * K.transition x y := mul_le_mul_of_nonneg_right (ih x) (K.nonneg x y)
          _ = _ := by rw [div_mul_eq_mul_div, hbal x y, div_mul_eq_mul_div]
      _ = (π y / π start) * ∑ x ∈ ball, K.transition y x := (Finset.mul_sum ..).symm
      _ ≤ _ := mul_le_of_le_one_right (div_nonneg (hπ y) hstart.le) (K.sum_transition_le_one ball y)

private theorem survival_succ_add_flux (ball boundary : Finset State) (hdis : Disjoint ball boundary)
    (hjump : ∀ x ∈ ball, ∀ y ∉ ball, y ∉ boundary → K.transition x y = 0) (start : State) (n : ℕ) :
    K.survival ball start (n + 1) +
      entryFlux (fun _ => K.survivingMass ball start n) K.transition ball boundary 0 = K.survival ball start n := by
  have hs (x : State) (hx : x ∈ ball) : (∑ y ∈ ball, K.transition x y) + ∑ y ∈ boundary, K.transition x y = 1 := by
    rw [← Finset.sum_union hdis, ← K.rowSum x]
    apply Finset.sum_subset (Finset.subset_univ _)
    intro y _ hy
    exact hjump x hx y (fun hm => hy (Finset.mem_union.mpr (Or.inl hm)))
      (fun hm => hy (Finset.mem_union.mpr (Or.inr hm)))
  calc
    _ = ∑ x ∈ ball, K.survivingMass ball start n x *
        ((∑ y ∈ ball, K.transition x y) + ∑ y ∈ boundary, K.transition x y) := by
      simp only [survival, survivingMass, entryFlux, mul_add, Finset.mul_sum, Finset.sum_add_distrib]
      rw [Finset.sum_comm (s := ball) (t := ball) (f := fun y x => K.survivingMass ball start n x * K.transition x y)]
    _ = _ := Finset.sum_congr rfl fun x hx => by rw [hs x hx, mul_one]

theorem exitAtSteps_bounds (ball boundary : Finset State) (hdis : Disjoint ball boundary)
    (hjump : ∀ x ∈ ball, ∀ y ∉ ball, y ∉ boundary → K.transition x y = 0)
    (π : State → ℝ) (start : State) (hmem : start ∈ ball) (hstart : 0 < π start)
    (hπ : ∀ y, 0 ≤ π y) (hbal : ∀ x y, π x * K.transition x y = π y * K.transition y x)
    (E : ℝ) (hE : ∀ y ∈ boundary, π y / π start ≤ E) (n : ℕ) :
    0 ≤ K.exitAtSteps ball start n ∧ K.exitAtSteps ball start n ≤ 1 ∧
      K.exitAtSteps ball start n ≤ (n : ℝ) * (boundary.card * E) := by
  have hone (k : ℕ) : K.exitAtSteps ball start k ≤ 1 :=
    sub_le_self _ (Finset.sum_nonneg fun y _ => K.survivingMass_nonneg ball start k y)
  induction n with
  | zero => simp [exitAtSteps, survival, survivingMass, hmem]
  | succ n ih =>
    let flux := entryFlux (fun _ => K.survivingMass ball start n) K.transition ball boundary 0
    have he : K.exitAtSteps ball start (n + 1) = K.exitAtSteps ball start n + flux := by
      have h := K.survival_succ_add_flux ball boundary hdis hjump start n
      unfold exitAtSteps flux
      linarith
    have hf : 0 ≤ flux := Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ =>
      mul_nonneg (K.survivingMass_nonneg ball start n x) (K.nonneg x y)
    have hb : flux ≤ boundary.card * E := by
      unfold flux
      rw [← one_mul (boundary.card : ℝ)]
      exact entryFlux_le _ _ ball boundary π (π start) 1 E 0 hstart (fun y _ => hπ y)
        K.nonneg (fun y _ => K.survivingMass_le_ratio ball π start hstart hπ hbal n y)
        (fun x _ y _ => hbal x y) (fun y _ => K.sum_transition_le_one ball y) hE zero_le_one
    refine ⟨he ▸ add_nonneg ih.1 hf, hone _, ?_⟩
    rw [he, Nat.cast_succ, add_mul, one_mul]
    exact add_le_add ih.2.2 hb

private def poissonWeight (r : ℝ≥0) (n : ℕ) : ℝ := Real.exp (-(r : ℝ)) * (r : ℝ) ^ n / n.factorial

private theorem poissonWeight_hasSum (r : ℝ≥0) : HasSum (poissonWeight r) 1 :=
  ProbabilityTheory.hasSum_one_poissonMeasure r

private theorem poissonWeight_mean (r : ℝ≥0) : HasSum (fun n => poissonWeight r n * (n : ℝ)) (r : ℝ) := by
  let f (n : ℕ) := poissonWeight r n * (n : ℝ)
  have hf (n : ℕ) : f (n + 1) = (r : ℝ) * poissonWeight r n := by
    have hfac : (n.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
    have hn : (n : ℝ) + 1 ≠ 0 := by positivity
    simp only [f, poissonWeight, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, pow_succ]
    field_simp <;> ring
  change HasSum f (r : ℝ)
  apply (hasSum_nat_add_iff' (f := f) 1).mp
  simp only [hf, Finset.sum_range_one, f, Nat.cast_zero, mul_zero, sub_zero]
  simpa only [mul_one] using (poissonWeight_hasSum r).mul_left (r : ℝ)

/-- Averaging the killed-chain event over a Poisson clock gives the
first-exit probability of the uniformized process. -/
def poissonExit (ball : Finset State) (start : State) (r : ℝ≥0) : ℝ :=
  ∑' n, poissonWeight r n * K.exitAtSteps ball start n

theorem poissonExit_le (ball boundary : Finset State) (hdis : Disjoint ball boundary)
    (hjump : ∀ x ∈ ball, ∀ y ∉ ball, y ∉ boundary → K.transition x y = 0)
    (π : State → ℝ) (start : State) (hmem : start ∈ ball) (hstart : 0 < π start)
    (hπ : ∀ y, 0 ≤ π y) (hbal : ∀ x y, π x * K.transition x y = π y * K.transition y x)
    (E : ℝ) (hE : ∀ y ∈ boundary, π y / π start ≤ E) (r : ℝ≥0) :
    K.poissonExit ball start r ≤ min 1 ((r : ℝ) * (boundary.card * E)) := by
  have he n := K.exitAtSteps_bounds ball boundary hdis hjump π start hmem hstart hπ hbal E hE n
  have hp (n : ℕ) : 0 ≤ poissonWeight r n := by unfold poissonWeight; positivity
  have hle (n : ℕ) : poissonWeight r n * K.exitAtSteps ball start n ≤ poissonWeight r n :=
    mul_le_of_le_one_right (hp n) (he n).2.1
  have hsum := poissonWeight_hasSum r
  have hprob := hsum.summable.of_nonneg_of_le (fun n => mul_nonneg (hp n) (he n).1) hle
  have hmean := (poissonWeight_mean r).mul_right ((boundary.card : ℝ) * E)
  unfold poissonExit
  refine le_min ((hprob.tsum_le_tsum hle hsum.summable).trans_eq hsum.tsum_eq) ?_
  refine (hprob.tsum_le_tsum (fun n => ?_) hmean.summable).trans_eq hmean.tsum_eq
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (he n).2.2 (hp n)

private theorem survival_univ (start : State) (n : ℕ) : K.survival Finset.univ start n = 1 := by
  induction n with
  | zero => simp [survival, survivingMass]
  | succ n ih =>
    have h := K.survival_succ_add_flux Finset.univ ∅ (by simp) (by simp) start n
    simpa only [entryFlux, Finset.sum_empty, Finset.sum_const_zero, add_zero, ih] using h

private theorem survivingMass_le_unrestricted (ball : Finset State) (start : State) (n : ℕ) (y : State) :
    K.survivingMass ball start n y ≤ K.survivingMass Finset.univ start n y := by
  induction n generalizing y with
  | zero => rfl
  | succ n ih =>
    rw [survivingMass, survivingMass]
    calc
      _ ≤ ∑ x ∈ ball, K.survivingMass Finset.univ start n x * K.transition x y :=
        Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_right (ih x) (K.nonneg x y)
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun x _ _ =>
        mul_nonneg (K.survivingMass_nonneg Finset.univ start n x) (K.nonneg x y))

private theorem position_subset_sum_le_one (S : Finset State) (start : State) (n : ℕ) :
    ∑ y ∈ S, K.survivingMass Finset.univ start n y ≤ 1 := by
  calc
    _ ≤ ∑ y, K.survivingMass Finset.univ start n y := Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.subset_univ _) (fun y _ _ => K.survivingMass_nonneg _ _ _ y)
    _ = _ := K.survival_univ start n

/-- The distribution of the final state at the specified Poisson time. -/
def poissonPosition (start : State) (r : ℝ≥0) (y : State) : ℝ :=
  ∑' n, poissonWeight r n * K.survivingMass Finset.univ start n y

theorem poissonPosition_nonneg (start : State) (r : ℝ≥0) (y : State) : 0 ≤ K.poissonPosition start r y :=
  tsum_nonneg fun n => mul_nonneg (by unfold poissonWeight; positivity) (K.survivingMass_nonneg _ _ _ _)

private theorem sum_poissonPosition (S : Finset State) (start : State) (r : ℝ≥0) :
    ∑ y ∈ S, K.poissonPosition start r y =
      ∑' n, poissonWeight r n * ∑ y ∈ S, K.survivingMass Finset.univ start n y := by
  have hp (n : ℕ) : 0 ≤ poissonWeight r n := by unfold poissonWeight; positivity
  have h (y : State) : Summable (fun n => poissonWeight r n * K.survivingMass Finset.univ start n y) := by
    apply (poissonWeight_hasSum r).summable.of_nonneg_of_le (fun n =>
      mul_nonneg (hp n) (K.survivingMass_nonneg _ _ _ y))
    intro n
    apply mul_le_of_le_one_right (hp n)
    simpa only [Finset.sum_singleton] using K.position_subset_sum_le_one {y} start n
  unfold poissonPosition
  rw [← Summable.tsum_finsetSum (fun y _ => h y)]
  exact tsum_congr fun n => (Finset.mul_sum ..).symm

theorem poissonPosition_sum_one (start : State) (r : ℝ≥0) : ∑ y, K.poissonPosition start r y = 1 := by
  rw [K.sum_poissonPosition Finset.univ start r]
  change (∑' n, poissonWeight r n * K.survival Finset.univ start n) = 1
  simp only [K.survival_univ, mul_one]
  exact (poissonWeight_hasSum r).tsum_eq

/-- Ending outside the ball requires an exit. This compares the actual
ordinary-chain position law with the killed-chain survival law. -/
theorem poissonPosition_ball_ge (ball : Finset State) (start : State) (r : ℝ≥0) :
    1 - K.poissonExit ball start r ≤ ∑ y ∈ ball, K.poissonPosition start r y := by
  have hmass (n : ℕ) : K.survival ball start n ≤ ∑ y ∈ ball, K.survivingMass Finset.univ start n y :=
    Finset.sum_le_sum fun y _ => K.survivingMass_le_unrestricted ball start n y
  have hp (n : ℕ) : 0 ≤ poissonWeight r n := by unfold poissonWeight; positivity
  have hs (n : ℕ) : 0 ≤ K.survival ball start n :=
    Finset.sum_nonneg fun y _ => K.survivingMass_nonneg ball start n y
  have hg (n : ℕ) : K.survival ball start n ≤ 1 := (hmass n).trans (K.position_subset_sum_le_one ball start n)
  have hstay : Summable (fun n => poissonWeight r n * K.survival ball start n) :=
    (poissonWeight_hasSum r).summable.of_nonneg_of_le (fun n => mul_nonneg (hp n) (hs n))
      (fun n => mul_le_of_le_one_right (hp n) (hg n))
  have hfailed : Summable (fun n => poissonWeight r n * K.exitAtSteps ball start n) :=
    (poissonWeight_hasSum r).summable.of_nonneg_of_le (fun n => mul_nonneg (hp n) (sub_nonneg.mpr (hg n)))
      (fun n => mul_le_of_le_one_right (hp n) (sub_le_self _ (hs n)))
  have htotal : Summable (fun n => poissonWeight r n * ∑ y ∈ ball, K.survivingMass Finset.univ start n y) :=
    (poissonWeight_hasSum r).summable.of_nonneg_of_le
      (fun n => mul_nonneg (hp n) (Finset.sum_nonneg fun y _ => K.survivingMass_nonneg _ _ _ y))
      (fun n => mul_le_of_le_one_right (hp n) (K.position_subset_sum_le_one ball start n))
  have hc : (∑' n, poissonWeight r n * K.survival ball start n) + K.poissonExit ball start r = 1 := by
    unfold poissonExit
    rw [← hstay.tsum_add hfailed]
    have h (x : ℝ) : x + (1 - x) = 1 := by ring
    simp only [exitAtSteps, ← mul_add, h, mul_one]
    exact (poissonWeight_hasSum r).tsum_eq
  rw [K.sum_poissonPosition]
  have he : 1 - K.poissonExit ball start r = ∑' n, poissonWeight r n * K.survival ball start n := by linarith only [hc]
  rw [he]
  exact hstay.tsum_le_tsum (fun n => mul_le_mul_of_nonneg_left (hmass n) (hp n)) htotal

end FiniteTransitionKernel

structure FiniteJumpRates (State : Type) [Fintype State] where
  rate : State → State → ℝ
  nonneg : ∀ x y, 0 ≤ rate x y
  clock : ℝ≥0
  clock_pos : 0 < clock
  rowBound : ∀ x, ∑ y, rate x y ≤ (clock : ℝ)

namespace FiniteJumpRates

variable {State : Type} [Fintype State] [DecidableEq State] (Q : FiniteJumpRates State)

/-- Add a holding probability so the jump proposals form a stochastic matrix. -/
def kernel : FiniteTransitionKernel State where
  transition x y := Q.rate x y / Q.clock + if x = y then 1 - (∑ z, Q.rate x z) / Q.clock else 0
  nonneg x y := by
    apply add_nonneg (div_nonneg (Q.nonneg x y) Q.clock.coe_nonneg)
    split
    · exact sub_nonneg.mpr ((div_le_one (show (0 : ℝ) < (Q.clock : ℝ) from Q.clock_pos)).mpr (Q.rowBound x))
    · exact le_rfl
  rowSum x := by
    rw [Finset.sum_add_distrib, ← Finset.sum_div]
    simp [eq_comm]

theorem kernel_balance (π : State → ℝ) (hbal : ∀ x y, π x * Q.rate x y = π y * Q.rate y x) :
    ∀ x y, π x * Q.kernel.transition x y = π y * Q.kernel.transition y x := by
  intro x y
  by_cases h : x = y
  · subst y; rfl
  · simp only [kernel, h, Ne.symm h, if_false, add_zero, ← mul_div_assoc, hbal x y]

def firstExit (ball : Finset State) (start : State) (t : ℝ≥0) : ℝ := Q.kernel.poissonExit ball start (Q.clock * t)

/-- Finite reversible jump-process first-exit inequality. -/
theorem firstExit_le (ball boundary : Finset State) (hdis : Disjoint ball boundary)
    (hjump : ∀ x ∈ ball, ∀ y ∉ ball, y ∉ boundary → Q.rate x y = 0)
    (π : State → ℝ) (start : State) (hmem : start ∈ ball) (hstart : 0 < π start)
    (hπ : ∀ y, 0 ≤ π y) (hbal : ∀ x y, π x * Q.rate x y = π y * Q.rate y x)
    (E : ℝ) (hE : ∀ y ∈ boundary, π y / π start ≤ E) (t : ℝ≥0) :
    Q.firstExit ball start t ≤ min 1 ((t : ℝ) * ((Q.clock : ℝ) * boundary.card * E)) := by
  have hj (x : State) (hx : x ∈ ball) (y : State) (hy : y ∉ ball) (hy' : y ∉ boundary) : Q.kernel.transition x y = 0 := by
    have hn : x ≠ y := fun h => hy (h ▸ hx)
    simp [kernel, hn, hjump x hx y hy hy']
  have h := Q.kernel.poissonExit_le ball boundary hdis hj π start hmem hstart hπ (Q.kernel_balance π hbal) E hE (Q.clock * t)
  have hf : ((Q.clock * t : ℝ≥0) : ℝ) * (boundary.card * E) = (t : ℝ) * ((Q.clock : ℝ) * boundary.card * E) := by
    push_cast
    ring
  simpa only [firstExit, hf] using h

end FiniteJumpRates

end

end QLDPCEncoding
