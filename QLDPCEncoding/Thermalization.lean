import QEC.Semantics.Core.OperatorTraceNorm
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Finite thermalization estimates

The entry-rate bound uses reversibility of the transition kernels and
rates. The physical trace-distance bound uses a projector on the
unrecovered Hilbert space.
-/

namespace QLDPCEncoding

open MeasureTheory

noncomputable section

section FirstExit

variable {State : Type*}

def entryFlux (p : ℝ → State → ℝ) (q : State → State → ℝ)
    (ball boundary : Finset State) (s : ℝ) : ℝ :=
  ∑ x ∈ ball, ∑ y ∈ boundary, p s x * q x y

/-- Pointwise entrance flux under reversible occupation and rate bounds. -/
theorem entryFlux_le (p : ℝ → State → ℝ) (q : State → State → ℝ)
    (ball boundary : Finset State) (π : State → ℝ) (π₀ C E s : ℝ)
    (hπ₀ : 0 < π₀) (hπ : ∀ y ∈ boundary, 0 ≤ π y)
    (hq : ∀ x y, 0 ≤ q x y)
    (hocc : ∀ x ∈ ball, p s x ≤ π x / π₀)
    (hbal : ∀ x ∈ ball, ∀ y ∈ boundary, π x * q x y = π y * q y x)
    (hrate : ∀ y ∈ boundary, ∑ x ∈ ball, q y x ≤ C)
    (henergy : ∀ y ∈ boundary, π y / π₀ ≤ E) (hC : 0 ≤ C) :
    entryFlux p q ball boundary s ≤ C * (boundary.card : ℝ) * E := by
  calc
    _ ≤ ∑ x ∈ ball, ∑ y ∈ boundary, (π y / π₀) * q y x := by
      apply Finset.sum_le_sum
      intro x hx
      apply Finset.sum_le_sum
      intro y hy
      calc
        _ ≤ (π x / π₀) * q x y := mul_le_mul_of_nonneg_right (hocc x hx) (hq x y)
        _ = _ := by rw [div_mul_eq_mul_div, hbal x hx y hy, div_mul_eq_mul_div]
    _ = ∑ y ∈ boundary, (π y / π₀) * ∑ x ∈ ball, q y x := by
      rw [Finset.sum_comm]
      simp_rw [Finset.mul_sum]
    _ ≤ ∑ _y ∈ boundary, E * C := by
      apply Finset.sum_le_sum
      intro y hy
      exact (mul_le_mul_of_nonneg_left (hrate y hy) (div_nonneg (hπ y hy) hπ₀.le)).trans
        (mul_le_mul_of_nonneg_right (henergy y hy) hC)
    _ = _ := by simp [nsmul_eq_mul]; ring

/-- Detailed balance for the time-`s` kernel bounds occupation by the
stationary mass ratio, since the reverse transition is a probability. -/
theorem occupation_le_stationary_ratio (p : State → State → ℝ) (π : State → ℝ)
    (start x : State) (hstart : 0 < π start) (hx : 0 ≤ π x)
    (hbal : π start * p start x = π x * p x start) (hp : p x start ≤ 1) :
    p start x ≤ π x / π start := by
  apply (le_div_iff₀ hstart).mpr
  rw [mul_comm, hbal]
  simpa only [mul_one] using mul_le_mul_of_nonneg_left hp hx

/-- Integrate the reversible entrance flux. The probability-to-flux
inequality states the first-exit counting premise for the process. -/
theorem first_exit_bound_of_flux
    (p : ℝ → State → ℝ) (q : State → State → ℝ) (ball boundary : Finset State)
    (π : State → ℝ) (π₀ C E t probability : ℝ)
    (hπ₀ : 0 < π₀) (hπ : ∀ y ∈ boundary, 0 ≤ π y)
    (hq : ∀ x y, 0 ≤ q x y)
    (hocc : ∀ s ∈ Set.Icc 0 t, ∀ x ∈ ball, p s x ≤ π x / π₀)
    (hbal : ∀ x ∈ ball, ∀ y ∈ boundary, π x * q x y = π y * q y x)
    (hrate : ∀ y ∈ boundary, ∑ x ∈ ball, q y x ≤ C)
    (henergy : ∀ y ∈ boundary, π y / π₀ ≤ E) (hC : 0 ≤ C) (ht : 0 ≤ t)
    (hi : IntervalIntegrable (entryFlux p q ball boundary) volume 0 t)
    (hprobability : probability ≤ 1)
    (hcount : probability ≤ ∫ s in (0 : ℝ)..t, entryFlux p q ball boundary s) :
    probability ≤ min 1 (t * (C * boundary.card * E)) := by
  apply le_min hprobability
  apply hcount.trans
  have h := intervalIntegral.integral_mono_on ht hi (intervalIntegrable_const (c :=
    C * (boundary.card : ℝ) * E)) (fun s hs =>
      entryFlux_le p q ball boundary π π₀ C E s hπ₀ hπ hq (hocc s hs) hbal hrate henergy hC)
  simpa only [intervalIntegral.integral_const, sub_zero, smul_eq_mul] using h

end FirstExit

section TraceDistance

open QEC.Semantics

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [FiniteDimensional ℂ H] [Nontrivial H]

/-- The half trace norm used for physical state distinguishability. -/
def physicalTraceDistance (ρ σ : DensityOperator H) : ℝ :=
  traceNorm (ρ.toOperator - σ.toOperator) / 2

private theorem signedProjection_contraction (P : Operator H) (hP : IsStarProjection P) :
    operatorNorm (P + P - 1) ≤ 1 := by
  let : CompleteSpace H := FiniteDimensional.complete ℂ H
  let p := LinearMap.toContinuousLinearMap P
  have hp : IsStarProjection p := LinearMap.isStarProjection_toContinuousLinearMap_iff.mpr hP
  let s := p + p - 1
  have hs : star s = s := by simp [s, hp.isSelfAdjoint.star_eq]
  have hsq : s * s = 1 := by
    simp only [s, sub_mul, mul_sub, add_mul, mul_add, hp.isIdempotentElem.eq, one_mul, mul_one]
    abel
  have hu : s ∈ unitary (H →L[ℂ] H) := by
    constructor <;> simpa only [hs] using hsq
  change ‖LinearMap.toContinuousLinearMap (P + P - 1)‖ ≤ 1
  have hc : LinearMap.toContinuousLinearMap (P + P - 1) = s := by
    ext x
    rfl
  rw [hc, CStarRing.norm_of_mem_unitary hu]

/-- A signed contraction bounds the change in an event or energy expectation. -/
theorem expectation_gap_traceDistance (P : Operator H)
    (hP : operatorNorm (P + P - 1) ≤ 1) (ρ σ : DensityOperator H) :
    |(LinearMap.trace ℂ H (P * ρ.toOperator)).re -
       (LinearMap.trace ℂ H (P * σ.toOperator)).re| ≤ physicalTraceDistance ρ σ := by
  let D := ρ.toOperator - σ.toOperator
  have hD : LinearMap.trace ℂ H D = 0 := by simp [D, ρ.trace_one, σ.trace_one]
  let z := LinearMap.trace ℂ H (P * D)
  have hz : z.re = (LinearMap.trace ℂ H (P * ρ.toOperator)).re -
      (LinearMap.trace ℂ H (P * σ.toOperator)).re := by simp [z, D, mul_sub]
  have h : LinearMap.trace ℂ H ((P + P - 1) * D) = z + z := by
    simp [z, sub_mul, add_mul, hD]
  have hnorm := (Complex.abs_re_le_norm _).trans
    ((norm_trace_le_traceNorm ((P + P - 1) * D)).trans (traceNorm_mul_left_le _ _))
  have hnorm' := hnorm.trans (mul_le_of_le_one_left (traceNorm_nonneg D) hP)
  rw [h, Complex.add_re, ← two_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), hz]
    at hnorm'
  unfold physicalTraceDistance
  linarith

/-- An average of check penalties obeys the same trace-distance bound
as each individual projection. -/
theorem expectation_gap_projection_average {κ : Type*} [Fintype κ] (P : κ → Operator H)
    (hP : ∀ a, IsStarProjection (P a)) (w : κ → ℝ) (hw : ∀ a, 0 ≤ w a) (hs : ∑ a, w a = 1)
    (ρ σ : DensityOperator H) :
    let E := ∑ a, (w a : ℂ) • P a
    |(LinearMap.trace ℂ H (E * ρ.toOperator)).re - (LinearMap.trace ℂ H (E * σ.toOperator)).re| ≤
      physicalTraceDistance ρ σ := by
  let E := ∑ a, (w a : ℂ) • P a
  let value (τ : DensityOperator H) (a : κ) := (LinearMap.trace ℂ H (P a * τ.toOperator)).re
  have he (τ : DensityOperator H) : (LinearMap.trace ℂ H (E * τ.toOperator)).re = ∑ a, w a * value τ a := by
    dsimp only [E, value]
    rw [Finset.sum_mul, map_sum, Complex.re_sum]
    apply Finset.sum_congr rfl
    intro a _
    rw [smul_mul_assoc, map_smul]
    simp [smul_eq_mul, Complex.mul_re]
  change |(LinearMap.trace ℂ H (E * ρ.toOperator)).re - (LinearMap.trace ℂ H (E * σ.toOperator)).re| ≤ _
  rw [he ρ, he σ, ← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ a, |w a * value ρ a - w a * value σ a| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ a, w a * physicalTraceDistance ρ σ := by
      apply Finset.sum_le_sum
      intro a _
      rw [← mul_sub, abs_mul, abs_of_nonneg (hw a)]
      exact mul_le_mul_of_nonneg_left (expectation_gap_traceDistance (P a) (signedProjection_contraction _ (hP a)) ρ σ) (hw a)
    _ = _ := by rw [← Finset.sum_mul, hs, one_mul]

/-- The physical projector witness gives the trace-distance lower bound. -/
theorem physical_mixing_bound (P : Operator H) (hP : IsStarProjection P)
    (ρ σ : DensityOperator H) (failure equilibriumMass : ℝ)
    (hstay : 1 - failure ≤ (LinearMap.trace ℂ H (P * ρ.toOperator)).re)
    (heq : (LinearMap.trace ℂ H (P * σ.toOperator)).re ≤ equilibriumMass) :
    1 - equilibriumMass - failure ≤ physicalTraceDistance ρ σ := by
  exact (show 1 - equilibriumMass - failure ≤
    (LinearMap.trace ℂ H (P * ρ.toOperator)).re -
      (LinearMap.trace ℂ H (P * σ.toOperator)).re by linarith).trans
    ((le_abs_self _).trans (expectation_gap_traceDistance P (signedProjection_contraction P hP) ρ σ))

end TraceDistance

end

end QLDPCEncoding
