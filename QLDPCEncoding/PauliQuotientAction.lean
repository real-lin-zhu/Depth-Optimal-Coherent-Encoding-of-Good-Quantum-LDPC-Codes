import QLDPCEncoding.CorrectableBallProjector

/-!
# Physical action of the stabilizer quotient

A Pauli representative of an error class acts on ground-space vectors
up to one common unit scalar. Conjugation of any ground-space operator
therefore depends only on its class.
-/

namespace QLDPCEncoding

open QEC.Coding QEC.Coding.CSSGibbs QEC.Coding.PauliSymplectic QEC.Coding.StabilizerCode QEC.Semantics

noncomputable section

variable {I κZ κX : Type} [Fintype I] [DecidableEq I]
  [Fintype κZ] [Fintype κX] [DecidableEq κZ] [DecidableEq κX]
variable (P : Bits I →ₗ[Bit] Bits κZ) (Q : Bits I →ₗ[Bit] Bits κX)
variable (horth : ∀ p q, wordPairing (parityCheckRow P p) (parityCheckRow Q q) = 0)

local notation "SX" => LinearCode.carrier (parityCheckRowCode (ι := I) Q)
local notation "SZ" => LinearCode.carrier (parityCheckRowCode (ι := I) P)
local notation "Reg" => Qubit.QubitRegister I
local notation "Ground" => projector P Q horth 0

/-- Forget stored phases and like-type stabilizers. -/
def physicalPauliClass (E : Binary I) : CSSPauliCoset (I := I) SX SZ :=
  ((SX).prod SZ).mkQ (E.vector.xPart, E.vector.zPart)

@[simp] theorem physicalPauliClass_mul (E F : Binary I) :
    physicalPauliClass P Q (binaryMul E F) = physicalPauliClass P Q E + physicalPauliClass P Q F := by
  change ((SX).prod SZ).mkQ ((E.vector.xPart, E.vector.zPart) + (F.vector.xPart, F.vector.zPart)) = _
  rw [map_add]
  rfl

@[simp] theorem physicalPauliClass_dagger (E : Binary I) :
    physicalPauliClass P Q (binaryDagger E) = physicalPauliClass P Q E := rfl

@[simp] theorem physicalPauliClass_one : physicalPauliClass P Q binaryOne = 0 :=
  ((SX).prod SZ).mkQ.map_zero

@[simp] theorem physicalPauliClass_minimalClass (e : CSSPauliCoset (I := I) SX SZ) :
    physicalPauliClass P Q (minimalClassPauli P Q e) = e := minimalClassPauli_mkQ P Q e

private theorem norm_binaryPauliPhase (p : Bit) : ‖binaryPhaseScalar p‖ = 1 := by
  by_cases hp : p = 0 <;> simp [binaryPhaseScalar, hp]

private theorem norm_hermitianPauliPhase (E : Binary I) : ‖hermitianPhaseScalar E‖ = 1 := by
  simp [hermitianPhaseScalar, norm_pow]

/-- Any representatives of a class agree on the ground space up to a
phase that is independent of the input vector. -/
theorem physicalPauliClass_ground_action (E F : Binary I) (hclass : physicalPauliClass P Q E = physicalPauliClass P Q F) :
    ∃ c : ℂ, ‖c‖ = 1 ∧
      (toHermitianQubitOperator F).comp Ground = c • (toHermitianQubitOperator E).comp Ground := by
  let R := binaryMul (binaryDagger E) F
  have hR : physicalPauliClass P Q R = 0 := by
    rw [show R = binaryMul (binaryDagger E) F from rfl, physicalPauliClass_mul,
      physicalPauliClass_dagger, hclass, binary_add_self]
  have hm : (binaryCSSStabilizerCodeOfParityChecks P Q horth).InGeneratedGroupUpToSign R := by
    apply (inGeneratedGroupUpToSign_binaryCSSStabilizerCodeOfParityChecks_iff P Q horth R).mpr
    exact (Submodule.Quotient.mk_eq_zero _).mp hR
  obtain ⟨b, hb⟩ := scalar_action_on_code_of_inGeneratedGroupUpToSign
    (binaryCSSSourceValidStabilizerOfParityChecks P Q horth) R hm
  let a := hermitianPhaseScalar E
  let z := hermitianPhaseScalar F * binaryPhaseScalar b
  let c := z / a
  have ha : ‖a‖ = 1 := norm_hermitianPauliPhase E
  have ha0 : a ≠ 0 := fun he => by rw [he, norm_zero] at ha; norm_num at ha
  have hc : ‖c‖ = 1 := by
    dsimp only [c, z]
    rw [norm_div, norm_mul, norm_hermitianPauliPhase, norm_binaryPauliPhase, ha]
    norm_num
  have hca : c * a = z := div_mul_cancel₀ _ ha0
  have hmul : toQubitOperator F = toQubitOperator E * toQubitOperator R := by
    dsimp only [R]
    rw [toQubitOperator_binaryMul, ← mul_assoc, ← toQubitOperator_binaryMul,
      binaryMul_binaryDagger_right, toQubitOperator_one, one_mul]
  refine ⟨c, hc, ?_⟩
  apply LinearMap.ext
  intro ψ
  let η := Ground ψ
  have hη : η ∈ (binaryCSSSourceValidStabilizerOfParityChecks P Q horth).1.code.carrier := by
    have hs : η ∈ sector P Q horth 0 := ⟨ψ, rfl⟩
    rw [sector_zero_eq_code] at hs
    exact hs
  change hermitianPhaseScalar F • toQubitOperator F η = c • (a • toQubitOperator E η)
  rw [hmul, Module.End.mul_apply, hb η hη, map_smul, smul_smul, smul_smul, hca]

/-- Conjugation by a physical error is well defined on the stabilizer
quotient for inputs supported on the ground space. -/
theorem physicalPauliClass_conjugation (E F : Binary I) (hclass : physicalPauliClass P Q E = physicalPauliClass P Q F)
    (A : Operator Reg) (hA : (Ground).comp (A.comp Ground) = A) :
    (toHermitianQubitOperator F).comp (A.comp (LinearMap.adjoint (toHermitianQubitOperator F))) =
      (toHermitianQubitOperator E).comp (A.comp (LinearMap.adjoint (toHermitianQubitOperator E))) := by
  obtain ⟨c, hc, h⟩ := physicalPauliClass_ground_action P Q horth E F hclass
  let U := toHermitianQubitOperator E
  let V := toHermitianQubitOperator F
  have hs (T : Operator Reg) :
      T.comp (A.comp (LinearMap.adjoint T)) =
        (T.comp Ground).comp (A.comp (LinearMap.adjoint (T.comp Ground))) := by
    calc
      _ = T.comp (((Ground).comp (A.comp Ground)).comp (LinearMap.adjoint T)) := by rw [hA]
      _ = _ := by rw [LinearMap.adjoint_comp, projector_adjoint]; simp only [LinearMap.comp_assoc]
  have hstar : star c * c = 1 := by
    change (starRingEnd ℂ) c * c = _
    rw [mul_comm, Complex.mul_conj, ← Complex.sq_norm, hc, one_pow, Complex.ofReal_one]
  have hadj : LinearMap.adjoint (c • U.comp Ground) = star c • LinearMap.adjoint (U.comp Ground) :=
    map_smulₛₗ (LinearMap.adjoint : Operator Reg ≃ₗ⋆[ℂ] Operator Reg) c (U.comp Ground)
  change V.comp (A.comp (LinearMap.adjoint V)) = U.comp (A.comp (LinearMap.adjoint U))
  rw [hs V, hs U, show V.comp Ground = c • U.comp Ground from h, hadj]
  apply LinearMap.ext
  intro x
  simp only [LinearMap.comp_apply, LinearMap.smul_apply, map_smul, smul_smul, hstar, one_smul]

end

end QLDPCEncoding
