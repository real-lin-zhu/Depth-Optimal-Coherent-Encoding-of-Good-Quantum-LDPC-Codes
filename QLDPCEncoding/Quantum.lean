import QLDPCEncoding.Lines
import QEC.Coding.Stabilizer.BasisAction

/-!
# Coherent semantics of reversible binary maps

Lean-QECert supplies the signed Pauli operators. The basis permutation
implements the binary map coherently and intertwines those actual operators.
-/

namespace QLDPCEncoding

open QEC.Coding QEC.Coding.PauliSymplectic QEC.Semantics

noncomputable section

variable {ι κ τ : Type} [Fintype ι] [Fintype κ] [Fintype τ]
  [DecidableEq ι] [DecidableEq κ] [DecidableEq τ]

abbrev ket (ι : Type) [Fintype ι] [DecidableEq ι] (x : Bits ι) :
    Qubit.QubitRegister ι := EuclideanSpace.basisFun (Bits ι) ℂ x

/-- Phase-free lift of a reversible bitstring map to a unitary. -/
def coherent (f : Bits ι ≃ Bits κ) : Qubit.QubitRegister ι ≃ₗᵢ[ℂ] Qubit.QubitRegister κ :=
  (EuclideanSpace.basisFun (Bits ι) ℂ).equiv (EuclideanSpace.basisFun (Bits κ) ℂ) f

@[simp] theorem coherent_apply_ket (f : Bits ι ≃ Bits κ) (x : Bits ι) :
    coherent f (ket ι x) = ket κ (f x) :=
  OrthonormalBasis.equiv_apply_basis (EuclideanSpace.basisFun (Bits ι) ℂ)
    (EuclideanSpace.basisFun (Bits κ) ℂ) f x

theorem coherent_comp (f : Bits ι ≃ Bits κ) (g : Bits κ ≃ Bits τ) :
    (coherent f).trans (coherent g) = coherent (f.trans g) := by
  apply (EuclideanSpace.basisFun (Bits ι) ℂ).toBasis.ext_linearIsometryEquiv
  intro x
  change coherent g (coherent f (ket ι x)) = coherent (f.trans g) (ket ι x)
  simp only [coherent_apply_ket, Equiv.trans_apply]

/-- X supports transform covariantly, with the positive sign retained. -/
theorem coherent_intertwines_x (f : Bits ι ≃ₗ[Bit] Bits κ) (x : Bits ι) :
    (coherent f.toEquiv).toLinearEquiv.toLinearMap.comp (toQubitOperator (cssXCheck x)) =
      (toQubitOperator (cssXCheck (f x))).comp (coherent f.toEquiv).toLinearEquiv.toLinearMap := by
  apply (EuclideanSpace.basisFun (Bits ι) ℂ).toBasis.ext
  intro y
  change coherent f.toEquiv (toQubitOperator (cssXCheck x) (ket ι y)) =
    toQubitOperator (cssXCheck (f x)) (coherent f.toEquiv (ket ι y))
  rw [cssXCheck_apply_basis, coherent_apply_ket, coherent_apply_ket, cssXCheck_apply_basis]
  exact congrArg (ket κ) (f.map_add y x)

/-- Pulling back Z uses the actual finite-coordinate transpose pairing. -/
theorem coherent_intertwines_z (f : Bits ι ≃ₗ[Bit] Bits κ) (z : Bits κ) :
    (coherent f.toEquiv).toLinearEquiv.toLinearMap.comp
        (toQubitOperator (cssZCheck (wordLinearMapTranspose f.toLinearMap z))) =
      (toQubitOperator (cssZCheck z)).comp (coherent f.toEquiv).toLinearEquiv.toLinearMap := by
  apply (EuclideanSpace.basisFun (Bits ι) ℂ).toBasis.ext
  intro y
  change coherent f.toEquiv
      (toQubitOperator (cssZCheck (wordLinearMapTranspose f.toLinearMap z)) (ket ι y)) =
    toQubitOperator (cssZCheck z) (coherent f.toEquiv (ket ι y))
  rw [cssZCheck_apply_basis]
  change coherent f.toEquiv
      (binaryPhaseScalar (wordPairing (wordLinearMapTranspose f.toLinearMap z) y) • ket ι y) = _
  rw [map_smul, coherent_apply_ket, cssZCheck_apply_basis,
    wordPairing_wordLinearMapTranspose]
  rfl

/-- Basis labels for a joint register include the untouched reference word. -/
def withReference (f : Bits ι ≃ Bits κ) (τ : Type) :
    Bits (ι ⊕ τ) ≃ Bits (κ ⊕ τ) :=
  (Equiv.sumArrowEquivProdArrow ι τ Bit).trans
    ((f.prodCongr (Equiv.refl (Bits τ))).trans (Equiv.sumArrowEquivProdArrow κ τ Bit).symm)

/-- Equality on the full basis is equality of the joint unitaries, so the
same identity applies to every entangled superposition. -/
theorem coherent_reference_ext (f g : Bits ι ≃ Bits κ) (h : ∀ x, f x = g x) :
    coherent (withReference f τ) = coherent (withReference g τ) := by
  have : f = g := Equiv.ext h
  rw [this]

end

end QLDPCEncoding
