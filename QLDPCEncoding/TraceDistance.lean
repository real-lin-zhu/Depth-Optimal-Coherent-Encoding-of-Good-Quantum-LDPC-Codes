import QEC.Semantics.Core.OperatorTraceNorm

/-! Trace-distance bounds on projection averages for the low-temperature depth proof. -/
namespace QLDPCEncoding
noncomputable section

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

end TraceDistance

end

end QLDPCEncoding
