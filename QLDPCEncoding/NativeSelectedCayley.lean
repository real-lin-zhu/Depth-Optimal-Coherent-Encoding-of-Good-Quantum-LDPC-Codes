import QLDPCEncoding.CayleyBoundaries
import QLDPCEncoding.PivotCosetSupport

/-!
# The simple Cayley moves on the selected pivot subgroup
-/

namespace QLDPCEncoding

noncomputable section

section Subgroup

variable {G : Type*} [Group G] [Fintype G] [DecidableEq G]

/-- Viewing a cut inside a subgroup from the ambient group gives the
same directed boundary when every permitted move lies in the subgroup. -/
theorem card_cayleyCrossings_subgroup (K : Subgroup G) [Fintype K] (S B : Finset K) :
    (cayleyCrossings (S.map (Function.Embedding.subtype fun x : G => x ∈ K))
      (B.map (Function.Embedding.subtype fun x : G => x ∈ K))).card = (cayleyCrossings S B).card := by
  classical
  let e : K ↪ G := Function.Embedding.subtype fun x : G => x ∈ K
  have hMem (U : Finset K) (x : K) : x.val ∈ U.map e ↔ x ∈ U := by
    change e x ∈ U.map e ↔ x ∈ U
    simp
  have hIn (y : G) (hy : y ∈ B.map e) : y ∈ K := by
    obtain ⟨x, _, rfl⟩ := Finset.mem_map.mp hy
    exact x.property
  symm
  apply Finset.card_bij (fun p _ => (p.1.val, p.2.val))
  · rintro ⟨s, x⟩ h
    rw [mem_cayleyCrossings] at h ⊢
    change s.val ∈ S.map e ∧ ¬(x.val ∈ B.map e ↔ (s * x).val ∈ B.map e)
    rwa [hMem, hMem, hMem]
  · rintro ⟨s, x⟩ _ ⟨t, y⟩ _ h
    exact Prod.ext (Subtype.ext (congrArg Prod.fst h)) (Subtype.ext (congrArg Prod.snd h))
  · rintro ⟨s, x⟩ h
    obtain ⟨hs, hSplit⟩ := mem_cayleyCrossings.mp h
    obtain ⟨k, hk, hke⟩ := Finset.mem_map.mp hs
    change k.val = s at hke
    subst s
    have hOr : x ∈ B.map e ∨ k.val * x ∈ B.map e := by
      by_contra! hn
      exact hSplit ⟨fun h => (hn.1 h).elim, fun h => (hn.2 h).elim⟩
    have hx : x ∈ K := by
      rcases hOr with hB | hB
      · exact hIn x hB
      · have hh := K.mul_mem (K.inv_mem k.property) (hIn _ hB)
        simpa only [inv_mul_cancel_left] using hh
    let j : K := ⟨x, hx⟩
    refine ⟨(k, j), mem_cayleyCrossings.mpr ⟨hk, ?_⟩, rfl⟩
    change ¬(j.val ∈ B.map e ↔ (k * j).val ∈ B.map e) at hSplit
    rwa [hMem, hMem] at hSplit

end Subgroup

namespace SystematicNativePivot

variable {A J G : Type} [Group G] [Fintype A] [Fintype J] [Fintype G]
  [DecidableEq A] [DecidableEq J] [DecidableEq G]
  {L : PairedLabels A G} {H : Matrix J A Bit} (P : SystematicNativePivot L H)
  (base : P.selectedPivotLabels)

def selectedRelativeShift (a : P.selectedPivotLabels) : P.selectedPivotSubgroup base :=
  ⟨(L.generator base.val)⁻¹ * L.generator a.val, Subgroup.subset_closure ⟨a, rfl⟩⟩

private def selectedShifts : Finset (P.selectedPivotSubgroup base) :=
  Finset.univ.image (P.selectedRelativeShift base)

/-- Keep each nontrivial selected relative shift and its inverse once. -/
def selectedPivotGenerators : Finset (P.selectedPivotSubgroup base) :=
  (P.selectedShifts base ∪ (P.selectedShifts base).image (fun h => h⁻¹)).erase 1

theorem selectedRelativeShift_mem_generators (a : P.selectedPivotLabels) (ha : P.selectedRelativeShift base a ≠ 1) :
    P.selectedRelativeShift base a ∈ P.selectedPivotGenerators base := by
  exact Finset.mem_erase.mpr ⟨ha, Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ a))⟩

theorem one_not_mem_selectedPivotGenerators : (1 : P.selectedPivotSubgroup base) ∉ P.selectedPivotGenerators base :=
  Finset.notMem_erase _ _

theorem selectedPivotGenerators_inv_mem {s : P.selectedPivotSubgroup base} (hs : s ∈ P.selectedPivotGenerators base) :
    s⁻¹ ∈ P.selectedPivotGenerators base := by
  obtain ⟨hn, hm⟩ := Finset.mem_erase.mp hs
  refine Finset.mem_erase.mpr ⟨by simpa using hn, ?_⟩
  rcases Finset.mem_union.mp hm with h | h
  · exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ h)
  · obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp h
    exact Finset.mem_union_left _ (by simpa using hr)

theorem selectedPivotGenerators_closure :
    Subgroup.closure (P.selectedPivotGenerators base : Set (P.selectedPivotSubgroup base)) = ⊤ := by
  let K := P.selectedPivotSubgroup base
  let U := Subgroup.closure (P.selectedPivotGenerators base : Set K)
  have hKU : K ≤ U.map K.subtype := by
    apply (Subgroup.closure_le _).mpr
    rintro _ ⟨a, rfl⟩
    refine ⟨P.selectedRelativeShift base a, ?_, rfl⟩
    by_cases ha : P.selectedRelativeShift base a = 1
    · rw [ha]
      exact U.one_mem
    · exact Subgroup.subset_closure (P.selectedRelativeShift_mem_generators base a ha)
  apply top_unique
  intro x _
  obtain ⟨y, hy, he⟩ := hKU x.property
  exact (show y = x from Subtype.ext he) ▸ hy

end SystematicNativePivot

end

end QLDPCEncoding
