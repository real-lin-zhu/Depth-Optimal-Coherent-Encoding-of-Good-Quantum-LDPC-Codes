import QLDPCEncoding.Factorization
import QEC.Coding.QuantumTanner.TensorDuality
import Mathlib.LinearAlgebra.Projection
import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Spanning the local tensor checks

Expand rows in a basis of the row code. Each coefficient column is a
linear combination of the original columns, so the row and column
constraints give a span by pure tensors of the two local codes.
-/

namespace QLDPCEncoding.Tanner

open QEC.Coding QEC.Coding.QuantumTanner
open scoped BigOperators

noncomputable section

variable {A B C D : Type} [Fintype A] [Fintype B]

def tensorWord (a : Bits A) (b : Bits B) : Bits (A × B) := fun p => a p.1 * b p.2

theorem tensorWord_mem {CA : LinearCode Bit A} {CB : LinearCode Bit B} {a : Bits A} {b : Bits B}
    (ha : a ∈ CA.carrier) (hb : b ∈ CB.carrier) : tensorWord a b ∈ (tensorCode CA CB).carrier := by
  apply (mem_tensorCode CA CB _).mpr
  constructor
  · intro j
    have he : columnRestriction j (tensorWord a b) = b j • a := by
      funext i
      exact mul_comm (a i) (b j)
    rw [he]
    exact CA.carrier.smul_mem _ ha
  · intro i
    exact CB.carrier.smul_mem (a i) hb

private theorem tensorCode_le_of_tensorWords (CA : LinearCode Bit A) (CB : LinearCode Bit B)
    (S : Submodule Bit (Bits (A × B)))
    (hS : ∀ a ∈ CA.carrier, ∀ b ∈ CB.carrier, tensorWord a b ∈ S) : (tensorCode CA CB).carrier ≤ S := by
  classical
  intro z hz
  obtain ⟨hc, hr⟩ := (mem_tensorCode CA CB z).mp hz
  let I := Fin (Module.finrank Bit CB.carrier)
  let b : Module.Basis I Bit CB.carrier := Module.finBasis Bit CB.carrier
  let E : Bits I →ₗ[Bit] Bits B := CB.carrier.subtype.comp b.equivFun.symm.toLinearMap
  let D := E.leftInverse
  have hinj : Function.Injective E := Subtype.val_injective.comp b.equivFun.symm.injective
  let c (i : I) (a : A) := D (rowRestriction a z) i
  have hcoeff (i : I) : c i ∈ CA.carrier := by
    have he : c i = ∑ j : B, D (Pi.single j (1 : Bit)) i • columnRestriction j z := by
      funext a
      have hD := wordLinearMapTranspose_eq_sum_parityCheckRows (transpose D) (rowRestriction a z)
      change transpose (transpose D) (rowRestriction a z) =
        ∑ j : B, (rowRestriction a z) j • transpose (transpose D) (Pi.single j (1 : Bit)) at hD
      rw [transpose_transpose] at hD
      simpa only [c, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, rowRestriction, columnRestriction,
        LinearMap.coe_mk, AddHom.coe_mk, mul_comm] using congrFun hD i
    rw [he]
    exact Submodule.sum_mem _ fun j _ => CA.carrier.smul_mem _ (hc j)
  have hrows (a : A) : E (D (rowRestriction a z)) = rowRestriction a z := by
    let u : CB.carrier := ⟨rowRestriction a z, hr a⟩
    have hu : E (b.equivFun u) = rowRestriction a z := by
      change (b.equivFun.symm (b.equivFun u)).val = u.val
      rw [LinearEquiv.symm_apply_apply]
    rw [← hu]
    exact congrArg E (E.leftInverse_apply_of_inj (LinearMap.ker_eq_bot.mpr hinj) _)
  have hE (w : Bits I) : E w = ∑ i : I, w i • (b i).val := by
    change (b.equivFun.symm w).val = _
    simp only [Module.Basis.equivFun_symm_apply, Submodule.coe_sum, Submodule.coe_smul]
  have hzsum : z = ∑ i : I, tensorWord (c i) (b i).val := by
    funext ⟨a, j⟩
    have he := hrows a
    rw [hE] at he
    simpa only [c, tensorWord, rowRestriction, LinearMap.coe_mk, AddHom.coe_mk, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul] using (congrFun he j).symm
  rw [hzsum]
  exact Submodule.sum_mem _ fun i _ => hS (c i) (hcoeff i) (b i).val (b i).prop

/-- Any two generating families give a tensor-check generating family for
the actual row-and-column tensor space. -/
theorem tensorCode_eq_span (CA : LinearCode Bit A) (CB : LinearCode Bit B)
    (a : C → Bits A) (b : D → Bits B)
    (ha : Submodule.span Bit (Set.range a) = CA.carrier) (hb : Submodule.span Bit (Set.range b) = CB.carrier) :
    (tensorCode CA CB).carrier = Submodule.span Bit (Set.range fun p : C × D => tensorWord (a p.1) (b p.2)) := by
  let S := Submodule.span Bit (Set.range fun p : C × D => tensorWord (a p.1) (b p.2))
  apply le_antisymm
  · apply tensorCode_le_of_tensorWords
    let left (v : Bits B) : Bits A →ₗ[Bit] Bits (A × B) :=
      { toFun := fun u => tensorWord u v
        map_add' := by intro u u'; funext p; exact add_mul _ _ _
        map_smul' := by intro r u; funext p; exact mul_assoc _ _ _ }
    let right (u : Bits A) : Bits B →ₗ[Bit] Bits (A × B) :=
      { toFun := tensorWord u
        map_add' := by intro v v'; funext p; exact mul_add _ _ _
        map_smul' := by intro r v; funext p; exact mul_left_comm _ _ _ }
    have hright (i : C) : CB.carrier ≤ S.comap (right (a i)) := by
      rw [← hb]
      apply Submodule.span_le.mpr
      rintro y ⟨j, rfl⟩
      exact Submodule.subset_span ⟨(i, j), rfl⟩
    intro u hu v hv
    have hleft : CA.carrier ≤ S.comap (left v) := by
      rw [← ha]
      apply Submodule.span_le.mpr
      rintro x ⟨i, rfl⟩
      exact hright i hv
    exact hleft hu
  · apply Submodule.span_le.mpr
    rintro z ⟨⟨i, j⟩, rfl⟩
    apply tensorWord_mem
    · rw [← ha]
      exact Submodule.subset_span ⟨i, rfl⟩
    · rw [← hb]
      exact Submodule.subset_span ⟨j, rfl⟩

end

end QLDPCEncoding.Tanner
