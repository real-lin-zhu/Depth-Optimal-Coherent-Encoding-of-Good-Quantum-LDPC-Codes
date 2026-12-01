import QLDPCEncoding.SelectedPivotTranslations
import QEC.Coding.QuantumTanner.RobustnessTransport

/-!
# Coset support of a selected native solve
-/

namespace QLDPCEncoding

open QEC.Coding QEC.Coding.QuantumTanner
open scoped Matrix

noncomputable section

variable {J G : Type} [Group G] [Fintype G]

/-- Translate every pivot label by the same group element. -/
def leftAddressTranslation (a : G) : Line J G ≃ₗ[Bit] Line J G :=
  LinearEquiv.funCongrLeft Bit Bit ((Equiv.refl J).prodCongr (Equiv.mulLeft a⁻¹))

@[simp]
theorem leftAddressTranslation_apply (a : G) (x : Line J G) (j : J) (g : G) :
    leftAddressTranslation a x (j, g) = x (j, a⁻¹ * g) := rfl

theorem hammingWeight_leftAddressTranslation [Fintype J] (a : G) (x : Line J G) :
    HammingWeight (leftAddressTranslation a x) = HammingWeight x :=
  hammingWeight_comp_equiv ((Equiv.refl J).prodCongr (Equiv.mulLeft a⁻¹)) x

private theorem regularLine_apply_coeff_sum [Fintype J] (M : Matrix J J (MonoidAlgebra Bit G))
    (x : Line J G) (j : J) (g : G) :
    regularLine M x (j, g) = ∑ i, ∑ t ∈ (M j i).coeff.support, (M j i).coeff t * x (i, t⁻¹ * g) := by
  change (∑ i, M j i * lineOfCoefficients.symm x i).coeff g = _
  rw [MonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
  simp only [MonoidAlgebra.coeff_mul_apply_left, Finsupp.sum, lineOfCoefficients_symm_coeff]

namespace SystematicNativePivot

variable {A : Type} [Fintype A] [Fintype J] [DecidableEq A] [DecidableEq J] [DecidableEq G]
  {L : PairedLabels A G} {H : Matrix J A Bit} (P : SystematicNativePivot L H)
  (base : P.selectedPivotLabels)

/-- Normalize the equations by the same translation for the pivot
and the free load. -/
def relativePivotMap : Line J G ≃ₗ[Bit] Line J G :=
  (P.pivotMap .left).trans (leftAddressTranslation (L.generator base.val)⁻¹)

def relativeFreeLoad : Line P.lineFreeLabels G →ₗ[Bit] Line J G :=
  (leftAddressTranslation (L.generator base.val)⁻¹).toLinearMap.comp (P.freeLoadMap .left)

theorem relativePivot_solve (z : Line P.lineFreeLabels G) :
    (P.relativePivotMap base).symm (P.relativeFreeLoad base z) =
      (P.pivotMap .left).symm (P.freeLoadMap .left z) := by
  simp [relativePivotMap, relativeFreeLoad, LinearEquiv.trans_symm]

/-- Every nonzero entry of the relative forward pivot moves its input
address by one of the actual selected translations. -/
theorem relativePivot_entry_has_shift (i j : J) (x y : G)
    (hn : P.relativePivotMap base (Pi.single (i, x) 1) (j, y) ≠ 0) :
    ∃ a : P.selectedPivotLabels, y = ((L.generator base.val)⁻¹ * L.generator a.val) * x := by
  by_contra h
  apply hn
  change regularLine P.pivot.val (Pi.single (i, x) 1) (j, ((L.generator base.val)⁻¹)⁻¹ * y) = 0
  rw [inv_inv, regularLine_apply_coeff_sum]
  apply Finset.sum_eq_zero
  intro k _
  apply Finset.sum_eq_zero
  intro t ht
  have he : (k, t⁻¹ * (L.generator base.val * y)) ≠ (i, x) := by
    intro he
    have hx : t⁻¹ * (L.generator base.val * y) = x := congrArg Prod.snd he
    obtain ⟨a, ha⟩ := P.pivot_translation_has_selected_label j k ht
    apply h
    refine ⟨a, ?_⟩
    rw [ha, ← hx]
    simp [mul_assoc]
  simp [he]

private theorem relativePivot_preserves_support (allowed : Set G)
    (hClosed : ∀ h ∈ P.selectedPivotSubgroup base, ∀ g ∈ allowed, h * g ∈ allowed)
    (x : Line J G) (hx : x ∈ supportedOn {p : J × G | p.2 ∈ allowed}) :
    P.relativePivotMap base x ∈ supportedOn {p : J × G | p.2 ∈ allowed} := by
  rintro ⟨j, g⟩ hg
  change g ∉ allowed at hg
  change regularLine P.pivot.val x (j, ((L.generator base.val)⁻¹)⁻¹ * g) = 0
  rw [inv_inv, regularLine_apply_coeff_sum]
  apply Finset.sum_eq_zero
  intro k _
  apply Finset.sum_eq_zero
  intro t ht
  have hGroup := P.relativeShift_mem_selectedPivotSubgroup base j k ht
  have hOutside : t⁻¹ * (L.generator base.val * g) ∉ allowed := by
    intro hIn
    apply hg
    simpa only [mul_assoc, mul_inv_cancel_left, inv_mul_cancel_left] using hClosed _ hGroup _ hIn
  have hZero := hx (k, t⁻¹ * (L.generator base.val * g)) hOutside
  rw [hZero, mul_zero]

/-- The inverse preserves every union of right cosets. The forward
map restricts injectively to this finite subspace, so its restriction
is surjective as well. -/
theorem relativePivot_inverse_preserves_support (allowed : Set G)
    (hClosed : ∀ h ∈ P.selectedPivotSubgroup base, ∀ g ∈ allowed, h * g ∈ allowed)
    (x : Line J G) (hx : x ∈ supportedOn {p : J × G | p.2 ∈ allowed}) :
    (P.relativePivotMap base).symm x ∈ supportedOn {p : J × G | p.2 ∈ allowed} := by
  let S : Submodule Bit (Line J G) := supportedOn {p : J × G | p.2 ∈ allowed}
  let f (u : S) : S := ⟨P.relativePivotMap base u.val, P.relativePivot_preserves_support base allowed hClosed u.val u.property⟩
  have hInj : Function.Injective f := by
    intro u v h
    apply Subtype.ext
    apply (P.relativePivotMap base).injective
    exact congrArg (fun w : S => w.val) h
  obtain ⟨u, h⟩ := Finite.surjective_of_injective hInj ⟨x, hx⟩
  have he : P.relativePivotMap base u.val = x := congrArg (fun w : S => w.val) h
  rw [← he, LinearEquiv.symm_apply_apply]
  exact u.property

end SystematicNativePivot

end

end QLDPCEncoding
