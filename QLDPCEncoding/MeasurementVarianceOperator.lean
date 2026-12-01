import QLDPCEncoding.SeparatedMeasurementVariance

/-!
# Variance and the one-site departures from a product input

The input basis vector of all zeros is the common zero of the
one-site departure projections. Every other basis vector is counted
at least once by their sum. Unitary transport gives the variance
bound in terms of the transported projections.
-/

namespace QLDPCEncoding

open QEC.Semantics

noncomputable section

variable {H J : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteQuantumSystem H] [Fintype J]

def diagonalObservable (b : OrthonormalBasis J ℂ H) (f : J → ℝ) : Operator H :=
  b.toBasis.constr ℂ (fun j => (f j : ℂ) • b j)

@[simp] theorem diagonalObservable_on_basis (b : OrthonormalBasis J ℂ H) (f : J → ℝ) (j : J) :
    diagonalObservable b f (b j) = (f j : ℂ) • b j :=
  Module.Basis.constr_basis b.toBasis ℂ _ j

theorem diagonalObservable_inner (b : OrthonormalBasis J ℂ H) (f : J → ℝ) (v : H) (j : J) :
    inner ℂ (b j) (diagonalObservable b f v) = (f j : ℂ) * inner ℂ (b j) v := by
  classical
  conv_lhs => rw [← b.sum_repr' v]
  simp only [map_sum, map_smul, diagonalObservable_on_basis, inner_sum, inner_smul_right, OrthonormalBasis.inner_eq_ite]
  rw [Finset.sum_eq_single j]
  · simp [mul_comm]
  · intro i _ hi
    simp [Ne.symm hi]
  · simp

def vectorMeasurementProbability (b : OrthonormalBasis J ℂ H) (v : H) (j : J) : ℝ :=
  ‖inner ℂ (b j) v‖ ^ 2

theorem diagonalObservable_norm_sq (b : OrthonormalBasis J ℂ H) (f : J → ℝ) (v : H) :
    ‖diagonalObservable b f v‖ ^ 2 = ∑ j, vectorMeasurementProbability b v j * (f j) ^ 2 := by
  rw [← b.sum_sq_norm_inner_right (diagonalObservable b f v)]
  simp only [diagonalObservable_inner, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs,
    vectorMeasurementProbability, mul_comm]

theorem diagonalObservable_expectation (b : OrthonormalBasis J ℂ H) (f : J → ℝ) (v : H) :
    inner ℂ v (diagonalObservable b f v) = ((∑ j, vectorMeasurementProbability b v j * f j : ℝ) : ℂ) := by
  rw [← b.sum_inner_mul_inner v (diagonalObservable b f v), Complex.ofReal_sum]
  apply Finset.sum_congr rfl
  intro j _
  have hprod : inner ℂ v (b j) * inner ℂ (b j) v = (vectorMeasurementProbability b v j : ℂ) := by
    change inner ℂ v (b j) * inner ℂ (b j) v = (‖inner ℂ (b j) v‖ ^ 2 : ℝ)
    rw [← inner_conj_symm v (b j), mul_comm, Complex.mul_conj, Complex.sq_norm]
  rw [diagonalObservable_inner, Complex.ofReal_mul, ← hprod]
  ring

theorem diagonalObservable_norm_bound (b : OrthonormalBasis J ℂ H) (v : H) (f : J → ℝ) {c : ℝ}
    (hc : 0 ≤ c) (hf : ∀ j, |f j| ≤ c) :
    ‖diagonalObservable b f v‖ ^ 2 ≤ c ^ 2 * ‖v‖ ^ 2 := by
  rw [diagonalObservable_norm_sq, ← b.sum_sq_norm_inner_right v, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j _
  rw [mul_comm (c ^ 2), vectorMeasurementProbability, ← sq_abs (f j)]
  exact mul_le_mul_of_nonneg_left ((sq_le_sq₀ (abs_nonneg _) hc).mpr (hf j)) (sq_nonneg _)

variable {I O : Type} [Fintype I] [DecidableEq I] [Fintype O] [DecidableEq O]

def inputDeparture (b : OrthonormalBasis (Bits I) ℂ H) (q : I) : Operator H :=
  diagonalObservable b fun w => if w q = 0 then 0 else 1

theorem norm_sq_le_departure_sum (b : OrthonormalBasis (Bits I) ℂ H) (v : H) (hz : inner ℂ (b 0) v = 0) :
    ‖v‖ ^ 2 ≤ ∑ q, ‖inputDeparture b q v‖ ^ 2 := by
  classical
  rw [← b.sum_sq_norm_inner_right v]
  simp only [inputDeparture, diagonalObservable_norm_sq]
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro w _
  by_cases hw : w = 0
  · subst w
    simp [hz, vectorMeasurementProbability]
  · have hne : ∃ q, w q ≠ 0 := by
      by_contra! h
      exact hw (funext h)
    obtain ⟨q, hq⟩ := hne
    have hnonneg (i : I) : 0 ≤ vectorMeasurementProbability b v w * (if w i = 0 then (0 : ℝ) else 1) ^ 2 :=
      mul_nonneg (sq_nonneg _) (sq_nonneg _)
    calc
      _ = vectorMeasurementProbability b v w * (if w q = 0 then (0 : ℝ) else 1) ^ 2 := by
        simp [hq, vectorMeasurementProbability]
      _ ≤ _ := Finset.single_le_sum (fun i _ => hnonneg i) (Finset.mem_univ q)

def outputDeparture (input : OrthonormalBasis (Bits I) ℂ H) (U : H ≃ₗᵢ[ℂ] H) (q : I) : Operator H :=
  U.toLinearEquiv.toLinearMap.comp ((inputDeparture input q).comp U.symm.toLinearEquiv.toLinearMap)

theorem outputDeparture_on_input (input : OrthonormalBasis (Bits I) ℂ H) (U : H ≃ₗᵢ[ℂ] H) (q : I) :
    outputDeparture input U q (U (input 0)) = 0 := by
  change U (inputDeparture input q (U.symm (U (input 0)))) = 0
  rw [LinearIsometryEquiv.symm_apply_apply, inputDeparture, diagonalObservable_on_basis]
  simp

theorem outputDeparture_norm_sq_le (input : OrthonormalBasis (Bits I) ℂ H) (U : H ≃ₗᵢ[ℂ] H) (q : I) (v : H) :
    ‖outputDeparture input U q v‖ ^ 2 ≤ ‖v‖ ^ 2 := by
  change ‖U (inputDeparture input q (U.symm v))‖ ^ 2 ≤ ‖v‖ ^ 2
  rw [LinearIsometryEquiv.norm_map]
  have h := diagonalObservable_norm_bound input (U.symm v) (fun w => if w q = 0 then 0 else 1)
    (show 0 ≤ (1 : ℝ) by norm_num) (by intro w; split <;> norm_num)
  simpa only [inputDeparture, one_pow, one_mul, LinearIsometryEquiv.norm_map] using h

/-- The variance on the output is bounded by the sum of squared
one-site departure contributions. All quantities use the full state. -/
theorem measurementVariance_le_transported_departures
    (input : OrthonormalBasis (Bits I) ℂ H) (readout : OrthonormalBasis (Bits O) ℂ H)
    (U : H ≃ₗᵢ[ℂ] H) (f : Bits O → ℝ) :
    let ψ := U (input 0)
    let p := vectorMeasurementProbability readout ψ
    let centered := fun w => f w - measurementMean p f
    measurementVariance p f ≤ ∑ q, ‖outputDeparture input U q (diagonalObservable readout centered ψ)‖ ^ 2 := by
  let ψ := U (input 0)
  let p := vectorMeasurementProbability readout ψ
  let mean := measurementMean p f
  let centered := fun w => f w - mean
  let η := diagonalObservable readout centered ψ
  have hsum : ∑ w, p w = 1 := by
    rw [show (∑ w, p w) = ‖ψ‖ ^ 2 from readout.sum_sq_norm_inner_right ψ]
    simp [ψ]
  have hcenter : ∑ w, p w * centered w = 0 := by
    simp only [centered, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hsum, one_mul, mean, measurementMean, sub_self]
  have hη : inner ℂ ψ η = 0 := by
    rw [show η = diagonalObservable readout centered ψ from rfl, diagonalObservable_expectation, hcenter, Complex.ofReal_zero]
  have hinput : inner ℂ (input 0) (U.symm η) = 0 := by
    rw [← U.inner_map_map (input 0) (U.symm η), U.apply_symm_apply]
    exact hη
  calc
    _ = ‖η‖ ^ 2 := (diagonalObservable_norm_sq readout centered ψ).symm
    _ = ‖U.symm η‖ ^ 2 := by rw [LinearIsometryEquiv.norm_map]
    _ ≤ ∑ q, ‖inputDeparture input q (U.symm η)‖ ^ 2 := norm_sq_le_departure_sum input _ hinput
    _ = _ := by simp only [outputDeparture, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearIsometryEquiv.coe_toLinearEquiv,
      LinearIsometryEquiv.norm_map, η, centered, mean, p, ψ]

end

end QLDPCEncoding
