import QLDPCEncoding.NativeSyndromeWrite

namespace QLDPCEncoding.CSSEncoderExtension

open QEC.Coding QEC.Coding.CSSGibbs QEC.Coding.PauliSymplectic QEC.Semantics

noncomputable section

variable {I K Z X : Type}
  [Fintype I] [DecidableEq I] [Fintype K] [DecidableEq K]
  [Fintype Z] [DecidableEq Z] [Fintype X] [DecidableEq X]

variable (P : Bits I →ₗ[Bit] Bits Z) (Q : Bits I →ₗ[Bit] Bits X)
  (orthogonal : ∀ p q, wordPairing (parityCheckRow P p) (parityCheckRow Q q) = 0)
  (TZ : Bits Z →ₗ[Bit] Bits I) (TX : Bits X →ₗ[Bit] Bits I)
  (rightZ : ∀ s, P (TZ s) = s) (rightX : ∀ s, Q (TX s) = s)
  (V : Qubit.QubitRegister K →ₗᵢ[ℂ] Qubit.QubitRegister I)
  (rangeV : LinearMap.range V.toLinearMap = sector P Q orthogonal 0)

/-- Apply the positive Z Pauli after applying the positive X Pauli. -/
def writePauli (s : Bits (Z ⊕ X)) : Binary I :=
  binaryMul (cssZCheck (TX (s ∘ Sum.inr))) (cssXCheck (TZ (s ∘ Sum.inl)))

omit [DecidableEq I] [DecidableEq Z] [DecidableEq X] in
include orthogonal rightZ rightX in
theorem writePauli_syndrome (s : Bits (Z ⊕ X)) :
    stabilizerSyndrome (binaryCSSParityCheckGenerators P Q) (writePauli TZ TX s) = s := by
  rw [binaryCSSSyndrome_eq_classicalSyndromes P Q orthogonal]
  simp only [writePauli, binaryMul, cssZCheck, cssXCheck, zero_add, add_zero, rightZ, rightX]
  funext a
  cases a <;> rfl

private def column (j : Bits (Z ⊕ X) × Bits K) : Qubit.QubitRegister I :=
  toQubitOperator (writePauli TZ TX j.1) (V (ket K j.2))

include orthogonal rightZ rightX rangeV in
private theorem column_fixed (j : Bits (Z ⊕ X) × Bits K) :
    projector P Q orthogonal j.1 (column TZ TX V j) = column TZ TX V j := by
  let ψ := V (ket K j.2)
  have hψ : ψ ∈ sector P Q orthogonal 0 := rangeV ▸ LinearMap.mem_range_self V.toLinearMap _
  have hp := (projector_isProj P Q orthogonal 0).map_id ψ hψ
  apply (projector_fixed_iff P Q orthogonal j.1 _).mpr
  intro a
  have hf := (projector_fixed_iff P Q orthogonal 0 _).mp hp a
  rw [Pi.zero_apply, binaryPhaseScalar_zero, one_smul] at hf
  rw [column, check_on_pauli_of_fixed _ _ _ hf]
  rw [show stabilizerSyndromeBit (binaryCSSParityCheckGenerators P Q a)
      (writePauli TZ TX j.1) = j.1 a from
    congrFun (writePauli_syndrome P Q orthogonal TZ TX rightZ rightX j.1) a]

include orthogonal rightZ rightX rangeV in
private theorem columns_orthonormal : Orthonormal ℂ (column TZ TX V) := by
  classical
  rw [orthonormal_iff_ite]
  rintro ⟨s, i⟩ ⟨t, j⟩
  by_cases hst : s = t
  · subst t
    let W := toQubitOperator (writePauli TZ TX s)
    change inner ℂ (W (V (ket K i))) (W (V (ket K j))) = _
    rw [← LinearMap.adjoint_inner_right, ← LinearMap.comp_apply,
      toQubitOperator_adjoint_comp_self, Module.End.one_apply, V.inner_map_map]
    have h : inner ℂ (ket K i) (ket K j) = if i = j then 1 else 0 := by
      with_unfolding_all exact (EuclideanSpace.basisFun (Qubit.Bitstring K) ℂ).inner_eq_ite i j
    simpa only [Prod.mk.injEq, true_and] using h
  · let v := column TZ TX V (s, i)
    let w := column TZ TX V (t, j)
    have hv := column_fixed P Q orthogonal TZ TX rightZ rightX V rangeV (s, i)
    have hw := column_fixed P Q orthogonal TZ TX rightZ rightX V rangeV (t, j)
    have hz : projector P Q orthogonal s w = 0 := by
      change projector P Q orthogonal t w = w at hw
      rw [← hw, ← Module.End.mul_apply, projector_mul_of_ne P Q orthogonal s t hst, LinearMap.zero_apply]
    rw [if_neg (fun h => hst (congrArg Prod.fst h))]
    change inner ℂ v w = 0
    change projector P Q orthogonal s v = v at hv
    rw [← hv, ← LinearMap.adjoint_inner_right, projector_adjoint, hz, inner_zero_right]

include rightZ rightX rangeV in
private theorem columns_card :
    Fintype.card (Bits (Z ⊕ X) × Bits K) = Module.finrank ℂ (Qubit.QubitRegister I) := by
  have hK : Fintype.card (Bits K) = CSSGibbs.multiplicity P Q := by
    rw [show Fintype.card (Bits K) = Module.finrank ℂ (Qubit.QubitRegister K) from
      finrank_euclideanSpace.symm, ← LinearMap.finrank_range_of_inj V.injective, rangeV,
      sector_zero_finrank]
  have hZ : checkRank P = Fintype.card Z := checkRank_of_surjective P (fun s => ⟨TZ s, rightZ s⟩)
  have hX : checkRank Q = Fintype.card X := checkRank_of_surjective Q (fun s => ⟨TX s, rightX s⟩)
  have hc := checkRanks_le P Q orthogonal
  rw [hZ, hX] at hc
  rw [Fintype.card_prod, hK, Fintype.card_fun, Fintype.card_sum, ZMod.card,
    Qubit.finrank_qubitRegister, CSSGibbs.multiplicity, hZ, hX, ← pow_add]
  congr 1
  omega

private def basis : OrthonormalBasis (Bits (Z ⊕ X) × Bits K) ℂ (Qubit.QubitRegister I) :=
  (basisOfOrthonormalOfCardEqFinrank (columns_orthonormal P Q orthogonal TZ TX rightZ rightX V rangeV)
    (columns_card P Q orthogonal TZ TX rightZ rightX V rangeV)).toOrthonormalBasis (by
      simpa using columns_orthonormal P Q orthogonal TZ TX rightZ rightX V rangeV)

/-- Lemma 6.1's unitary on the logical and syndrome inputs of a specified encoder. -/
def unitary : Qubit.QubitRegister ((Z ⊕ X) ⊕ K) ≃ₗᵢ[ℂ] Qubit.QubitRegister I :=
  (EuclideanSpace.basisFun (Qubit.Bitstring ((Z ⊕ X) ⊕ K)) ℂ).equiv
    (basis P Q orthogonal TZ TX rightZ rightX V rangeV) (Equiv.sumArrowEquivProdArrow (Z ⊕ X) K (Fin 2))

theorem unitary_on_ket (w : Bits ((Z ⊕ X) ⊕ K)) :
    unitary P Q orthogonal TZ TX rightZ rightX V rangeV (ket ((Z ⊕ X) ⊕ K) w) =
      toQubitOperator (writePauli TZ TX (w ∘ Sum.inl)) (V (ket K (w ∘ Sum.inr))) := by
  calc
    _ = basis P Q orthogonal TZ TX rightZ rightX V rangeV (w ∘ Sum.inl, w ∘ Sum.inr) :=
      OrthonormalBasis.equiv_apply_basis (EuclideanSpace.basisFun (Qubit.Bitstring ((Z ⊕ X) ⊕ K)) ℂ)
        (basis P Q orthogonal TZ TX rightZ rightX V rangeV) (Equiv.sumArrowEquivProdArrow _ _ _) w
    _ = _ := by simp [basis, column]

theorem extends_encoder (w : Bits ((Z ⊕ X) ⊕ K)) (hw : w ∘ Sum.inl = 0) :
    unitary P Q orthogonal TZ TX rightZ rightX V rangeV (ket ((Z ⊕ X) ⊕ K) w) =
      V (ket K (w ∘ Sum.inr)) := by
  rw [unitary_on_ket, hw]
  have h : writePauli TZ TX 0 = binaryOne := by
    unfold writePauli
    rw [show (0 : Bits (Z ⊕ X)) ∘ Sum.inr = (0 : Bits X) from rfl,
      show (0 : Bits (Z ⊕ X)) ∘ Sum.inl = (0 : Bits Z) from rfl, map_zero, map_zero]
    simp [binaryMul, binaryMulPhase, cssZCheck, cssXCheck, binaryOne]
  rw [h, toQubitOperator_one, Module.End.one_apply]

theorem diagonalizes (w : Bits ((Z ⊕ X) ⊕ K)) (a : Z ⊕ X) :
    let ψ := unitary P Q orthogonal TZ TX rightZ rightX V rangeV (ket ((Z ⊕ X) ⊕ K) w)
    toQubitOperator (binaryCSSParityCheckGenerators P Q a) ψ =
      binaryPhaseScalar (w (Sum.inl a)) • ψ := by
  dsimp only
  rw [unitary_on_ket]
  exact (projector_fixed_iff P Q orthogonal _ _).mp
    (column_fixed P Q orthogonal TZ TX rightZ rightX V rangeV (w ∘ Sum.inl, w ∘ Sum.inr)) a

/-- Each conjugated stabilizer is a Z on the matching input syndrome wire. -/
theorem conjugates_checks (a : Z ⊕ X) :
    let U := unitary P Q orthogonal TZ TX rightZ rightX V rangeV
    let check := toQubitOperator (binaryCSSParityCheckGenerators P Q a)
    U.symm.toLinearEquiv.toLinearMap.comp (check.comp U.toLinearEquiv.toLinearMap) =
      toQubitOperator (cssZCheck (Pi.single (Sum.inl a : (Z ⊕ X) ⊕ K) 1)) := by
  dsimp only
  apply (EuclideanSpace.basisFun (Qubit.Bitstring ((Z ⊕ X) ⊕ K)) ℂ).toBasis.ext
  intro w
  change Bits ((Z ⊕ X) ⊕ K) at w
  let U := unitary P Q orthogonal TZ TX rightZ rightX V rangeV
  let ψ := ket ((Z ⊕ X) ⊕ K) w
  change U.symm (toQubitOperator (binaryCSSParityCheckGenerators P Q a) (U ψ)) =
    toQubitOperator (cssZCheck (Pi.single (Sum.inl a : (Z ⊕ X) ⊕ K) 1)) ψ
  rw [diagonalizes P Q orthogonal TZ TX rightZ rightX V rangeV w a, map_smul, U.symm_apply_apply]
  with_unfolding_all rw [cssZCheck_apply_basis]
  simp [wordPairing_apply, dotProduct, Pi.single_apply] <;> rfl

end
end QLDPCEncoding.CSSEncoderExtension
