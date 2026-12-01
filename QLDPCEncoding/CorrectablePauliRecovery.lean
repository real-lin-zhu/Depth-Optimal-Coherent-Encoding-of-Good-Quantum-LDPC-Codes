import QLDPCEncoding.CorrectableBallProjector

/-!
# A fixed recovery for the correctable Pauli ball

The syndrome projector selects a branch. The branch applies the
Hermitian Pauli of the unique low-weight class with that syndrome,
when present. The operator identity holds with an arbitrary reference.
-/

namespace QLDPCEncoding

open QEC.Coding QEC.Coding.CSSGibbs QEC.Coding.PauliSymplectic QEC.Coding.StabilizerCode QEC.Semantics
open scoped TensorProduct

noncomputable section

variable {I κZ κX : Type} [Fintype I] [DecidableEq I]
  [Fintype κZ] [Fintype κX] [DecidableEq κZ] [DecidableEq κX]
variable (P : Bits I →ₗ[Bit] Bits κZ) (Q : Bits I →ₗ[Bit] Bits κX)
variable (horth : ∀ p q, wordPairing (parityCheckRow P p) (parityCheckRow Q q) = 0)

local notation "SX" => LinearCode.carrier (parityCheckRowCode Q)
local notation "SZ" => LinearCode.carrier (parityCheckRowCode P)
local notation "Ω" => CSSPauliCoset SX SZ
local notation "Reg" => Qubit.QubitRegister I
local notation "Syn" => Bits (κZ ⊕ κX)
local notation "syndrome" => cssCosetSyndrome P Q horth

private def recoveryPauli (r : ℕ) (s : Syn) : Binary I := by
  classical
  exact if h : ∃ e : SmallPauliClasses P Q r, syndrome e.val = s then minimalClassPauli P Q (Classical.choose h).val else binaryOne

private theorem recoveryPauli_of_smallClass {d r : ℕ}
    (hd : SemanticStabilizerDistance (binaryCSSSourceValidStabilizerOfParityChecks P Q horth) d) (hr : 2 * r < d)
    (e : Ω) (he : cssCosetWeight SX SZ e ≤ r) : recoveryPauli P Q horth r (syndrome e) = minimalClassPauli P Q e := by
  have h : ∃ a : SmallPauliClasses P Q r, syndrome a.val = syndrome e := ⟨⟨e, he⟩, rfl⟩
  rw [recoveryPauli, dif_pos h]
  exact congrArg (minimalClassPauli P Q) (cssCosetSyndrome_injOn_smallWeight P Q horth hd hr
    (Classical.choose h).property he (Classical.choose_spec h))

def correctableRecoveryBranch (r : ℕ) (s : Syn) : Operator Reg :=
  toHermitianQubitOperator (recoveryPauli P Q horth r s) * projector P Q horth s

def correctableRecoveryFamily (r : ℕ) : FiniteKrausFamily Syn Reg Reg where
  operator := correctableRecoveryBranch P Q horth r

theorem correctableRecoveryFamily_complete (r : ℕ) : (correctableRecoveryFamily P Q horth r).Complete := by
  unfold FiniteKrausFamily.Complete
  calc
    _ = ∑ s : Syn, projector P Q horth s := by
      apply Finset.sum_congr rfl
      intro s _
      let U := toHermitianQubitOperator (recoveryPauli P Q horth r s)
      let B := projector P Q horth s
      have h : LinearMap.adjoint (U * B) = B * U := by
        change LinearMap.adjoint (U.comp B) = B.comp U
        rw [LinearMap.adjoint_comp, adjoint_toHermitianQubitOperator_eq_self, projector_adjoint]
      change LinearMap.adjoint (U * B) * (U * B) = B
      rw [h, mul_assoc B U (U * B), ← mul_assoc U U B, toHermitianQubitOperator_square, one_mul, projector_square]
    _ = _ := sum_projector P Q horth

def correctableRecoveryChannel (r : ℕ) : QuantumChannel Reg Reg :=
  (correctableRecoveryFamily P Q horth r).toQuantumChannel (correctableRecoveryFamily_complete P Q horth r)

theorem correctableRecoveryBranch_on_ground {d r : ℕ}
    (hd : SemanticStabilizerDistance (binaryCSSSourceValidStabilizerOfParityChecks P Q horth) d) (hr : 2 * r < d)
    (e : Ω) (he : cssCosetWeight SX SZ e ≤ r) (s : Syn) (ψ : Reg) (hψ : projector P Q horth 0 ψ = ψ) :
    correctableRecoveryBranch P Q horth r s (correctableBallRay P Q ψ e) = if s = syndrome e then ψ else 0 := by
  classical
  let v := correctableBallRay P Q ψ e
  have hv : projector P Q horth (syndrome e) v = v := correctableBallRay_in_sector P Q horth ψ hψ e
  by_cases hs : s = syndrome e
  · subst s
    change toHermitianQubitOperator (recoveryPauli P Q horth r (syndrome e)) (projector P Q horth (syndrome e) v) = _
    rw [if_pos rfl, recoveryPauli_of_smallClass P Q horth hd hr e he, hv]
    change (toHermitianQubitOperator (minimalClassPauli P Q e) * toHermitianQubitOperator (minimalClassPauli P Q e)) ψ = _
    rw [toHermitianQubitOperator_square, Module.End.one_apply]
  · have hz : projector P Q horth s v = 0 := by
      rw [← hv, ← Module.End.mul_apply, projector_mul_of_ne P Q horth _ _ hs, LinearMap.zero_apply]
    change toHermitianQubitOperator (recoveryPauli P Q horth r s) (projector P Q horth s v) = _
    rw [hz, map_zero, if_neg hs]

/-- The recovery branch acts as the identity or zero on the whole
ground space after the given correctable error. -/
theorem correctableRecoveryBranch_ground_operator {d r : ℕ}
    (hd : SemanticStabilizerDistance (binaryCSSSourceValidStabilizerOfParityChecks P Q horth) d) (hr : 2 * r < d)
    (e : Ω) (he : cssCosetWeight SX SZ e ≤ r) (s : Syn) :
    let U := toHermitianQubitOperator (minimalClassPauli P Q e)
    (correctableRecoveryBranch P Q horth r s).comp (U.comp (projector P Q horth 0)) =
      if s = syndrome e then projector P Q horth 0 else 0 := by
  classical
  apply LinearMap.ext
  intro ψ
  let x := projector P Q horth 0 ψ
  have hx : projector P Q horth 0 x = x := DFunLike.congr_fun (projector_square P Q horth 0) ψ
  have h := correctableRecoveryBranch_on_ground P Q horth hd hr e he s x hx
  by_cases hs : s = syndrome e <;> simpa only [hs, if_true, if_false, LinearMap.zero_apply, LinearMap.comp_apply,
    correctableBallRay, x] using h

/-- The branch identity is valid on a joint state of the block and an
arbitrary reference, including entangled ground-space states. -/
theorem correctableRecoveryBranch_with_reference {d r : ℕ}
    (hd : SemanticStabilizerDistance (binaryCSSSourceValidStabilizerOfParityChecks P Q horth) d) (hr : 2 * r < d)
    (e : Ω) (he : cssCosetWeight SX SZ e ≤ r) (s : Syn) {Ref : Type} [AddCommGroup Ref] [Module ℂ Ref]
    (ξ : Reg ⊗[ℂ] Ref) (hξ : TensorProduct.map (projector P Q horth 0) LinearMap.id ξ = ξ) :
    TensorProduct.map (correctableRecoveryBranch P Q horth r s) LinearMap.id
      (TensorProduct.map (toHermitianQubitOperator (minimalClassPauli P Q e)) LinearMap.id ξ) =
        if s = syndrome e then ξ else 0 := by
  classical
  let idR : Module.End ℂ Ref := LinearMap.id
  let U := toHermitianQubitOperator (minimalClassPauli P Q e)
  let B := correctableRecoveryBranch P Q horth r s
  let E := projector P Q horth 0
  calc
    _ = TensorProduct.map B idR (TensorProduct.map U idR (TensorProduct.map E idR ξ)) := by rw [hξ]
    _ = TensorProduct.map (B.comp (U.comp E)) idR ξ := by
      rw [TensorProduct.map_map, LinearMap.id_comp, TensorProduct.map_map, LinearMap.id_comp, LinearMap.comp_assoc]
    _ = _ := by
      rw [show B.comp (U.comp E) = if s = syndrome e then E else 0 from
        correctableRecoveryBranch_ground_operator P Q horth hd hr e he s]
      by_cases hs : s = syndrome e <;> simp [hs, E, idR, hξ]

end

end QLDPCEncoding
