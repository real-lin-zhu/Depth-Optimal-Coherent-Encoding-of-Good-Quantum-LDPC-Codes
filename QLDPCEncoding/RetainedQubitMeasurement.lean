import QLDPCEncoding.MeasurementVarianceOperator
import QEC.Semantics.Core.SubsystemOperatorAlgebra
import QEC.Semantics.Entropy.MatrixRelative

/-!
# Measuring a retained subsystem

The physical partial trace and measurement commute on every
diagonal observable of the retained product-basis labels.
This also gives equality of variance before and after discarding.
-/

namespace QLDPCEncoding

open QEC.Semantics
open QEC.Semantics.DensityOperator
open QEC.Semantics.FiniteMatrixEntropy
open scoped TensorProduct

noncomputable section

variable {I : Type} [Fintype I] [DecidableEq I]

abbrev qubitComputationalBasis (I : Type) [Fintype I] [DecidableEq I] :
    OrthonormalBasis (Bits I) ℂ (Qubit.QubitRegister I) :=
  EuclideanSpace.basisFun (Qubit.Bitstring I) ℂ

structure QubitProductReadout where
  basis (J : Type) [Fintype J] [DecidableEq J] : OrthonormalBasis (Bits J) ℂ (Qubit.QubitRegister J)
  factorizes {J : Type} [Fintype J] [DecidableEq J] (S : FiniteSubsystem J) (w : Bits J) :
    S.registerFactorization (basis J w) =
      (basis S.SelectedCoordinates (S.splitBitstring w).1) ⊗ₜ[ℂ]
        (basis S.ComplementCoordinates (S.splitBitstring w).2)

def computationalQubitReadout : QubitProductReadout where
  basis := qubitComputationalBasis
  factorizes S w := by with_unfolding_all exact S.registerFactorization_apply_basis w

variable (S : FiniteSubsystem I)
variable (readout : QubitProductReadout)
local notation "Reg" => Qubit.QubitRegister I
local notation "b" => readout.basis I
local notation "bS" => readout.basis S.SelectedCoordinates

set_option maxRecDepth 2000 in
private theorem diagonalObservable_extend (f : Bits S.SelectedCoordinates → ℝ) :
    S.extendLocalToRegister (diagonalObservable bS f) =
      diagonalObservable b (fun w => f (S.splitBitstring w).1) := by
  apply (b).toBasis.ext
  intro w
  let label : Qubit.Bitstring I := w
  let v : Reg := b w
  let s : Bits S.SelectedCoordinates := (S.splitBitstring label).1
  let selected : S.selectedSystem := bS s
  let discarded : S.complementSystem := readout.basis S.ComplementCoordinates (S.splitBitstring label).2
  have hF : S.registerFactorization.toLinearEquiv v = selected ⊗ₜ[ℂ] discarded :=
    readout.factorizes S w
  have hD : diagonalObservable b (fun w => f (S.splitBitstring w).1) v = (f s : ℂ) • v :=
    diagonalObservable_on_basis b _ w
  change S.extendLocalToRegister (diagonalObservable bS f) v =
    diagonalObservable b (fun w => f (S.splitBitstring w).1) v
  apply S.registerFactorization.toLinearEquiv.injective
  rw [FiniteSubsystem.extendLocalToRegister, UnitaryTransport.conjOperator_apply,
    UnitaryTransport.symm_toLinearEquiv, LinearEquiv.symm_symm, LinearEquiv.apply_symm_apply,
    hD, map_smul, hF]
  rw [FiniteSubsystem.extendLocal, TensorProduct.map_tmul, LinearMap.id_apply,
    show diagonalObservable bS f selected = (f s : ℂ) • selected from diagonalObservable_on_basis bS f s]
  simp [TensorProduct.smul_tmul']

theorem retainedQubitExpectation (ρ : DensityOperator Reg) (f : Bits S.SelectedCoordinates → ℝ) :
    realExpectation (S.selectedPartialTraceFromRegister.mapDensity ρ) (diagonalObservable bS f) =
      realExpectation ρ (diagonalObservable b (fun w => f (S.splitBitstring w).1)) := by
  let A := S.registerFactorization.conjOperator ρ.toOperator
  let D := diagonalObservable bS f
  let X := S.extendLocal D
  have hpair := partialTraceRightRaw_trace_pairing (readout.basis S.ComplementCoordinates) A D
  have hT : ((S.selectedPartialTraceFromRegister.mapDensity ρ).toOperator : Operator S.selectedSystem) =
      partialTraceRightRaw S.selectedSystem S.complementSystem A := rfl
  unfold realExpectation
  rw [hT, LinearMap.trace_mul_comm]
  change (LinearMap.trace ℂ S.selectedSystem
    (((partialTraceRightRaw S.selectedSystem S.complementSystem) A).comp D)).re = _
  rw [hpair, ← diagonalObservable_extend S readout]
  change (LinearMap.trace ℂ S.factorizedSystem (A * X)).re =
    (LinearMap.trace ℂ Reg (S.registerFactorization.symm.conjOperator X * ρ.toOperator)).re
  rw [LinearMap.trace_mul_comm (R := ℂ) (M := Reg) (S.registerFactorization.symm.conjOperator X) ρ.toOperator, ←
    S.registerFactorization.symm_conjOperator_conjOperator ρ.toOperator, ← UnitaryTransport.conjOperator_mul,
    UnitaryTransport.trace_conjOperator]

/-- The actual retained Born distribution agrees with the full Born
distribution on every function of the retained labels. -/
theorem retainedQubitBorn_expectation (ρ : DensityOperator Reg) (f : Bits S.SelectedCoordinates → ℝ) :
    (∑ w, basisBornProbability bS (S.selectedPartialTraceFromRegister.mapDensity ρ) w * f w) =
      ∑ w, basisBornProbability b ρ w * f (S.splitBitstring w).1 := by
  have h := retainedQubitExpectation S readout ρ f
  rw [realExpectation_of_basis_eigenvalues bS _ _ f (diagonalObservable_on_basis bS f),
    realExpectation_of_basis_eigenvalues b _ _ (fun w => f (S.splitBitstring w).1) (diagonalObservable_on_basis _ _)] at h
  simpa only [mul_comm] using h

theorem retainedQubitBorn_variance (ρ : DensityOperator Reg) (f : Bits S.SelectedCoordinates → ℝ) :
    measurementVariance (basisBornProbability bS (S.selectedPartialTraceFromRegister.mapDensity ρ)) f =
      measurementVariance (basisBornProbability b ρ) (fun w => f (S.splitBitstring w).1) := by
  have hmean := retainedQubitBorn_expectation S readout ρ f
  change measurementMean _ _ = measurementMean _ _ at hmean
  unfold measurementVariance
  rw [hmean]
  exact retainedQubitBorn_expectation S readout ρ (fun w => (f w -
    measurementMean (basisBornProbability b ρ) (fun v => f (S.splitBitstring v).1)) ^ 2)

theorem qubitSupported_readout_entry_zero {A : Operator Reg} (hA : S.OperatorSupportedOnRegister A)
    (x y : Bits I) (h : ∃ j ∉ S.selected, x j ≠ y j) :
    inner ℂ (b x) (A (b y)) = 0 := by
  obtain ⟨D, rfl⟩ := hA
  obtain ⟨j, hj, hxy⟩ := h
  let dX : Bits S.ComplementCoordinates := (S.splitBitstring x).2
  let dY : Bits S.ComplementCoordinates := (S.splitBitstring y).2
  have hne : dY ≠ dX := fun h => hxy (congrFun h.symm ⟨j, hj⟩)
  have hcomp := (readout.basis S.ComplementCoordinates).inner_eq_zero hne
  rw [← inner_conj_symm, FiniteSubsystem.extendLocalToRegister, UnitaryTransport.inner_conjOperator]
  simp only [UnitaryTransport.symm_toLinearEquiv, LinearEquiv.symm_symm]
  have hF (w : Bits I) : S.registerFactorization.toLinearEquiv (b w) =
      (bS (S.splitBitstring w).1) ⊗ₜ[ℂ] (readout.basis S.ComplementCoordinates (S.splitBitstring w).2) :=
    readout.factorizes S w
  rw [hF, hF, FiniteSubsystem.extendLocal, TensorProduct.map_tmul, LinearMap.id_apply, TensorProduct.inner_tmul]
  change (starRingEnd ℂ) (_ * inner ℂ (readout.basis S.ComplementCoordinates dY)
    (readout.basis S.ComplementCoordinates dX)) = _
  rw [hcomp, mul_zero, map_zero]

theorem vectorMeasurementProbability_eq_born_pure {H J : Type}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteQuantumSystem H] [Fintype J]
    (basis : OrthonormalBasis J ℂ H) (ψ : H) (hψ : ‖ψ‖ ^ 2 = 1) :
    vectorMeasurementProbability basis ψ = basisBornProbability basis (pureDensity ψ hψ) := by
  funext j
  unfold basisBornProbability vectorMeasurementProbability
  rw [pureDensity_toOperator]
  change ‖inner ℂ (basis j) ψ‖ ^ 2 = (inner ℂ (basis j) (inner ℂ ψ (basis j) • ψ)).re
  rw [inner_smul_right, ← inner_conj_symm ψ (basis j), mul_comm, Complex.mul_conj, Complex.ofReal_re, Complex.sq_norm]

end

end QLDPCEncoding
