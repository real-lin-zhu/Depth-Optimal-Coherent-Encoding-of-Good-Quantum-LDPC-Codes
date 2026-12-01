import QLDPCEncoding.NativeLogarithmicEncoding
import QLDPCEncoding.NativeThermalTrace

/-!
# Ground-state preparation from the all-zero physical input
-/

namespace QLDPCEncoding

open QEC.Coding QEC.Coding.CSSGibbs QEC.Coding.PauliSymplectic QEC.Semantics
open scoped ComplexOrder

noncomputable section

variable {A C E F G : Type} [Group G] [Fintype G] [DecidableEq G]
  [Fintype A] [Fintype C] [Fintype E] [Fintype F]
  [DecidableEq A] [DecidableEq C] [DecidableEq E] [DecidableEq F]
  (L R : PairedLabels A G) (H J : Matrix C A Bit)
  (KA : Module.Basis E Bit (LinearMap.ker H.mulVecLin)) (KB : Module.Basis F Bit (LinearMap.ker J.mulVecLin))

local notation "Physical" => Face A A G
local notation "ZChecks" => nativeZChecks L R H J KA
local notation "XChecks" => nativeXChecks L R H J KB

/-- The physical Hamiltonian is positive for nonnegative check gaps. -/
theorem nativeHamiltonian_positive_of_gap {I Z X : Type} [Fintype I] [DecidableEq I]
    [Fintype Z] [DecidableEq Z] [Fintype X] [DecidableEq X]
    (P : Bits I →ₗ[Bit] Bits Z) (Q : Bits I →ₗ[Bit] Bits X) (gap : Z ⊕ X → ℝ) (hg : ∀ a, 0 ≤ gap a) :
    LinearMap.IsPositive (nativeHamiltonian P Q gap) := by
  rw [nativeHamiltonian_eq_penalty_sum]
  apply LinearMap.isPositive_sum
  intro a _
  let T := nativeCheckPenalty P Q a
  have hT : IsStarProjection T := nativeCheckPenalty_isStarProjection P Q a
  have hs : LinearMap.adjoint T = T := hT.isSelfAdjoint
  have hpos := LinearMap.isPositive_adjoint_comp_self T
  change LinearMap.IsPositive (LinearMap.adjoint T * T) at hpos
  rw [hs, hT.isIdempotentElem.eq] at hpos
  exact hpos.smul_of_nonneg (c := (gap a : ℂ)) (Complex.nonneg_iff.mpr ⟨hg a, Complex.ofReal_im (gap a)⟩)

/-- One Hadamard layer followed by the encoder's CNOT layers prepares
a normalized vector of zero energy on the physical block. -/
def HasNativeGroundStatePreparation : Prop :=
  ∃ (S : Set Physical) (layers : List (List (CNOT Physical))),
    let ψ := coherent (CNOT.runPermutation layers.flatten) (hadamardLayer S (ket Physical 0))
    CNOT.ValidLayers layers ∧ ‖ψ‖ = 1 ∧ nativeHamiltonian ZChecks XChecks (checkSectorGap 1) ψ = 0 ∧
      1 + layers.length ≤ logarithmicNativeDepthCoefficient (Fintype.card A) (Fintype.card C) *
        (1 + Nat.log 2 (Fintype.card Physical))

local instance {I : Type} [Finite I] (S T : Set I) : Fintype (FreeSites S T) := Fintype.ofFinite _

set_option maxHeartbeats 800000 in
theorem nativeGroundStatePreparation_of_logarithmicEncoder (hEnc : HasLogarithmicNativeEncoder L R H J KA KB) :
    HasNativeGroundStatePreparation L R H J KA KB := by
  obtain ⟨P, Q, layers, hValid, _, hRange, _, hDepth⟩ := hEnc
  let S := systematicXSites P Q
  let T := systematicZSites P Q
  let U := coherent (CNOT.runPermutation layers.flatten)
  let b : OrthonormalBasis (Bits (FreeSites S T)) ℂ (Qubit.QubitRegister (FreeSites S T)) :=
    EuclideanSpace.basisFun (Qubit.Bitstring (FreeSites S T)) ℂ
  let ψ := U (hadamardLayer S (ket Physical 0))
  have hPad : padLogical S T 0 = 0 := by ext i; simp [padLogical]
  have hInit : prepareCoordinates S T (b 0) = hadamardLayer S (ket Physical 0) := by
    change (prepareCoordinates S T).toLinearMap (ket (FreeSites S T) 0) = _
    rw [prepareCoordinates_eq_hadamardLayer, LinearMap.comp_apply, zeroPadCoordinates_apply_ket, hPad]
  have hNorm : ‖ψ‖ = 1 := by
    calc
      ‖ψ‖ = ‖hadamardLayer S (ket Physical 0)‖ := U.norm_map _
      _ = ‖b 0‖ := by
        rw [← hInit]
        exact (prepareCoordinates S T).norm_map _
      _ = 1 := b.orthonormal.norm_eq_one 0
  have hψ : ψ ∈ (binaryCSSStabilizerCodeOfParityChecks ZChecks XChecks
      (nativeChecks_orthogonal L R H J KA KB)).code.carrier := by
    rw [← hRange]
    refine ⟨b 0, ?_⟩
    change U (hadamardLayer S (zeroPadCoordinates S T (ket (FreeSites S T) 0))) = ψ
    rw [zeroPadCoordinates_apply_ket, hPad]
  refine ⟨S, layers, hValid, hNorm, ?_, hDepth⟩
  change nativeHamiltonian ZChecks XChecks (checkSectorGap 1) ψ = 0
  change ψ ∈ (binaryStabilizerCommonFixedQuantumCode
    (binaryCSSCheckSet (parityCheckRowCode XChecks) (parityCheckRowCode ZChecks))).carrier at hψ
  rw [nativeHamiltonian_eq_penalty_sum, LinearMap.sum_apply]
  apply Finset.sum_eq_zero
  intro a _
  have hFixed := (mem_binaryStabilizerCommonFixedQuantumCode_carrier _ _).mp hψ _
    (binaryCSSParityCheckGenerator_mem_checkSet ZChecks XChecks a)
  simp [nativeCheckPenalty, hFixed]

end

end QLDPCEncoding
