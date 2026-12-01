import QLDPCEncoding.NativePivotLoads
import Mathlib.GroupTheory.Index

/-!
# Translation support of the selected native minor
-/

namespace QLDPCEncoding

open scoped Matrix

noncomputable section

namespace SystematicNativePivot

variable {A J G : Type} [Group G] [Fintype A] [Fintype J] [Fintype G]
  [DecidableEq A] [DecidableEq J] [DecidableEq G]
  {L : PairedLabels A G} {H : Matrix J A Bit} (P : SystematicNativePivot L H)

def selectedPivotLabels : Finset A := P.pivotLabels false ∪ P.pivotLabels true

theorem card_selectedPivotLabels : P.selectedPivotLabels.card = 2 * Fintype.card J := by
  rw [selectedPivotLabels, Finset.card_union_of_disjoint P.pivotLabels_disjoint]
  simp only [card_pivotLabels, two_mul]

/-- The normalized pivot uses translates only from the two selected
sets. -/
theorem pivot_coeff_zero_outside_selected (j k : J) (t : G)
    (ht : t ∉ P.selectedPivotLabels.image L.generator) : (P.pivot.val j k).coeff t = 0 := by
  rw [P.pivot_eq, normalizedShiftedBlock]
  change (∑ a : A, MonoidAlgebra.single (L.generator a) (H j (L.inverse a)) *
    MonoidAlgebra.single 1 (P.localChange.val a (P.second k))).coeff t = 0
  rw [MonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
  apply Finset.sum_eq_zero
  intro a _
  by_cases ha : a ∈ P.selectedPivotLabels
  · have hne : L.generator a ≠ t := fun h => ht (h ▸ Finset.mem_image_of_mem L.generator ha)
    rw [MonoidAlgebra.coeff_mul_single_apply, inv_one, mul_one]
    simp [Finsupp.single_apply, hne]
  · have hfirst : a ∉ Set.range P.first := by
      rintro ⟨i, rfl⟩
      exact ha (Finset.mem_union_left _ (Finset.mem_map.mpr ⟨i, Finset.mem_univ _, rfl⟩))
    have hsecond : a ≠ P.second k := by
      rintro rfl
      exact ha (Finset.mem_union_right _ (Finset.mem_map.mpr ⟨k, Finset.mem_univ _, rfl⟩))
    rw [P.fixes_complement a hfirst, Matrix.one_apply, if_neg hsecond]
    simp

/-- Relative generators after shifting a selected translating element
to the identity. No normality hypothesis is needed. -/
def selectedPivotSubgroup (base : P.selectedPivotLabels) : Subgroup G :=
  Subgroup.closure (Set.range fun a : P.selectedPivotLabels => (L.generator base.val)⁻¹ * L.generator a.val)

theorem pivot_translation_has_selected_label (j k : J) {t : G} (ht : t ∈ (P.pivot.val j k).coeff.support) :
    ∃ a : P.selectedPivotLabels, L.generator a.val = t := by
  have he : t ∈ P.selectedPivotLabels.image L.generator := by
    by_contra h
    exact (Finsupp.mem_support_iff.mp ht) (P.pivot_coeff_zero_outside_selected j k t h)
  obtain ⟨a, ha, he⟩ := Finset.mem_image.mp he
  exact ⟨⟨a, ha⟩, he⟩

theorem relativeShift_mem_selectedPivotSubgroup (base : P.selectedPivotLabels) (j k : J) {t : G}
    (ht : t ∈ (P.pivot.val j k).coeff.support) :
    (L.generator base.val)⁻¹ * t ∈ P.selectedPivotSubgroup base := by
  obtain ⟨a, rfl⟩ := P.pivot_translation_has_selected_label j k ht
  exact Subgroup.subset_closure ⟨a, rfl⟩

end SystematicNativePivot

end

end QLDPCEncoding
