import QLDPCEncoding.Coordinates
import QLDPCEncoding.Quantum

/-!
# Signed CSS code transport

The two binary check spaces are related by inverse transposes. On
Lean-QECert's Hilbert spaces this is an equality of common positive
eigenspaces under the coherent basis permutation.
-/

namespace QLDPCEncoding

open QEC.Coding QEC.Coding.PauliSymplectic QEC.Semantics

noncomputable section

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

def xImage (P : Bits ι ≃ₗ[Bit] Bits κ) (C : LinearCode Bit ι) : LinearCode Bit κ :=
  ⟨C.carrier.map P.toLinearMap⟩

def zImage (P : Bits ι ≃ₗ[Bit] Bits κ) (C : LinearCode Bit ι) : LinearCode Bit κ :=
  ⟨C.carrier.map (transpose P.symm.toLinearMap)⟩

theorem image_dual_le (P : Bits ι ≃ₗ[Bit] Bits κ) (X Z : LinearCode Bit ι)
    (h : Z.carrier ≤ X.dual.carrier) : (zImage P Z).carrier ≤ (xImage P X).dual.carrier := by
  intro z hz
  rcases hz with ⟨z, hz, rfl⟩
  apply (LinearCode.mem_dual _ _).mpr
  intro x hx
  rcases hx with ⟨x, hx, rfl⟩
  change wordPairing (transpose P.symm.toLinearMap z) (P x) = 0
  rw [wordPairing_wordLinearMapTranspose, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]
  exact X.orthogonal_of_mem_dual (h hz) hx

theorem mem_css_iff (X Z : LinearCode Bit ι) (h : Z.carrier ≤ X.dual.carrier)
    (ψ : Qubit.QubitRegister ι) :
    ψ ∈ (binaryCSSQuantumCodeOfDualLe X Z h).carrier ↔
      (∀ x ∈ X.carrier, toQubitOperator (cssXCheck x) ψ = ψ) ∧
      (∀ z ∈ Z.carrier, toQubitOperator (cssZCheck z) ψ = ψ) := by
  rw [mem_binaryCSSQuantumCodeOfDualLe_carrier]
  constructor
  · intro hp
    exact ⟨fun _ hx => hp _ (Or.inl ⟨_, hx, rfl⟩),
      fun _ hz => hp _ (Or.inr ⟨_, hz, rfl⟩)⟩
  · rintro ⟨hx, hz⟩ _ (⟨x, hx', rfl⟩ | ⟨z, hz', rfl⟩)
    · exact hx x hx'
    · exact hz z hz'

theorem coherent_css_iff (P : Bits ι ≃ₗ[Bit] Bits κ) (X Z : LinearCode Bit ι)
    (h : Z.carrier ≤ X.dual.carrier) (ψ : Qubit.QubitRegister ι) :
    coherent P.toEquiv ψ ∈
      (binaryCSSQuantumCodeOfDualLe (xImage P X) (zImage P Z) (image_dual_le P X Z h)).carrier ↔
    ψ ∈ (binaryCSSQuantumCodeOfDualLe X Z h).carrier := by
  rw [mem_css_iff, mem_css_iff]
  have intertwinesX (x : Bits ι) :
      coherent P.toEquiv (toQubitOperator (cssXCheck x) ψ) =
        toQubitOperator (cssXCheck (P x)) (coherent P.toEquiv ψ) :=
    DFunLike.congr_fun (coherent_intertwines_x P x) ψ
  have intertwinesZ (z : Bits ι) :
      coherent P.toEquiv (toQubitOperator (cssZCheck z) ψ) =
        toQubitOperator (cssZCheck (transpose P.symm.toLinearMap z)) (coherent P.toEquiv ψ) := by
    have he := DFunLike.congr_fun
      (coherent_intertwines_z P (transpose P.symm.toLinearMap z)) ψ
    have hz : (transpose P.toLinearMap) (transpose P.symm.toLinearMap z) = z := by
      change ((transpose P.toLinearMap).comp (transpose P.symm.toLinearMap)) z = z
      rw [← transpose_comp, LinearEquiv.symm_comp, transpose_id]
      rfl
    simpa only [LinearMap.comp_apply, LinearIsometryEquiv.coe_toLinearEquiv,
      LinearEquiv.coe_coe, hz] using he
  constructor
  · rintro ⟨hx, hz⟩
    exact ⟨fun x hX => (coherent P.toEquiv).injective
      ((intertwinesX x).trans (hx _ ⟨x, hX, rfl⟩)),
      fun z hZ => (coherent P.toEquiv).injective
        ((intertwinesZ z).trans (hz _ ⟨z, hZ, rfl⟩))⟩
  · rintro ⟨hx, hz⟩
    constructor
    · rintro _ ⟨x, hX, rfl⟩
      exact (intertwinesX x).symm.trans (congrArg _ (hx x hX))
    · rintro _ ⟨z, hZ, rfl⟩
      exact (intertwinesZ z).symm.trans (congrArg _ (hz z hZ))

theorem supported_checks_dual_le {S T : Set ι} (h : Disjoint S T) :
    (supportedOn T) ≤ (LinearCode.dual (⟨supportedOn S⟩ : LinearCode Bit ι)).carrier := by
  intro z hz
  apply (LinearCode.mem_dual _ _).2
  intro x hx
  rw [wordPairing_apply]
  refine Finset.sum_eq_zero fun i _ => ?_
  by_cases hi : i ∈ T
  · have hx' := hx i (fun hs => Set.disjoint_left.mp h hs hi)
    rw [hx', mul_zero]
  · rw [hz i hi, zero_mul]

end

end QLDPCEncoding
