import QLDPCEncoding.TranslationLayers

/-!
# Enumerating the nonzero translation coefficients

The list is obtained from the support of each group-algebra entry.
Repeated shifts in a block have already been combined over the binary field.
-/

namespace QLDPCEncoding

open scoped Matrix

section Enumeration

variable {G I J : Type*} [Group G] [DecidableEq G]
  [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

def translationSupport (M : Matrix J I (MonoidAlgebra Bit G)) : Finset (J × I × G) :=
  (Finset.univ : Finset (J × I)).biUnion fun p =>
    (M p.1 p.2).coeff.support.map
      ⟨fun g => (p.1, p.2, g), fun _ _ h => congrArg (fun k : J × I × G => k.2.2) h⟩

@[simp] theorem mem_translationSupport (M : Matrix J I (MonoidAlgebra Bit G)) (j : J) (i : I) (g : G) :
    (j, i, g) ∈ translationSupport M ↔ (M j i).coeff g ≠ 0 := by
  constructor
  · intro h
    obtain ⟨⟨j', i'⟩, _, hh⟩ := Finset.mem_biUnion.mp h
    obtain ⟨g', hg, h⟩ := Finset.mem_map.mp hh
    change (j', i', g') = (j, i, g) at h
    cases h
    exact Finsupp.mem_support_iff.mp hg
  · intro h
    exact Finset.mem_biUnion.mpr ⟨(j, i), Finset.mem_univ _,
      Finset.mem_map.mpr ⟨g, Finsupp.mem_support_iff.mpr h, rfl⟩⟩

private def termOfTriple (p : J × I × G) : TranslationTerm I J G :=
  ⟨p.2.1, p.1, p.2.2⟩

noncomputable def translationTerms (M : Matrix J I (MonoidAlgebra Bit G)) : List (TranslationTerm I J G) :=
  (translationSupport M).toList.map termOfTriple

@[simp] theorem length_translationTerms (M : Matrix J I (MonoidAlgebra Bit G)) :
    (translationTerms M).length = (translationSupport M).card := by
  simp [translationTerms, Finset.length_toList]

private theorem termOfTriple_coeff (p : J × I × G) (j : J) (i : I) (g : G) :
    ((termOfTriple p).matrix j i).coeff g = if p = (j, i, g) then 1 else 0 := by
  rcases p with ⟨a, b, h⟩
  by_cases ha : a = j
  · subst a
    by_cases hb : b = i
    · subst b
      simp [termOfTriple, TranslationTerm.matrix, Finsupp.single_apply]
    · simp [termOfTriple, TranslationTerm.matrix, hb, Ne.symm hb]
  · simp [termOfTriple, TranslationTerm.matrix, ha, Ne.symm ha]

theorem sum_translationTerms_matrix (M : Matrix J I (MonoidAlgebra Bit G)) :
    ((translationTerms M).map TranslationTerm.matrix).sum = M := by
  rw [translationTerms, List.map_map, ← List.sum_toFinset _ (translationSupport M).nodup_toList,
    Finset.toList_toFinset]
  apply Matrix.ext
  intro j i
  ext g
  rw [Matrix.sum_apply, MonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
  simp_rw [Function.comp_apply, termOfTriple_coeff]
  rw [Finset.sum_ite_eq']
  by_cases h : (M j i).coeff g = 0
  · simp [h]
  · have hb : ∀ a : Bit, a = 0 ∨ a = 1 := by decide
    simp [(hb _).resolve_left h]

/-- Bound the list by a set of possible shifts shared across the blocks. -/
theorem length_translationTerms_le (M : Matrix J I (MonoidAlgebra Bit G)) (s : Finset G)
    (h : ∀ j i g, g ∉ s → (M j i).coeff g = 0) :
    (translationTerms M).length ≤ Fintype.card J * Fintype.card I * s.card := by
  have hs : translationSupport M ⊆ (Finset.univ : Finset J) ×ˢ ((Finset.univ : Finset I) ×ˢ s) := by
    rintro ⟨j, i, g⟩ hg
    have hs : g ∈ s := by
      by_contra hn
      exact (mem_translationSupport _ _ _ _).mp hg (h j i g hn)
    simp [hs]
  rw [length_translationTerms]
  simpa only [Finset.card_product, Finset.card_univ, mul_assoc] using Finset.card_le_card hs

end Enumeration

section LocalMatrices

variable {G I J K L : Type*} [Group G] [Fintype I] [Fintype J]

/-- Multiplying by matrices of address-independent binary maps contributes
only existing shifts to the product. -/
theorem coeff_zero_after_local_changes (M : Matrix J I (MonoidAlgebra Bit G))
    (C : Matrix K J Bit) (D : Matrix I L Bit) (g : G)
    (h : ∀ j i, (M j i).coeff g = 0) (k : K) (l : L) :
    ((C.map (algebraMap Bit (MonoidAlgebra Bit G)) * M *
      D.map (algebraMap Bit (MonoidAlgebra Bit G)) : Matrix K L (MonoidAlgebra Bit G)) k l).coeff g = 0 := by
  let A : Matrix K I (MonoidAlgebra Bit G) := C.map (algebraMap Bit (MonoidAlgebra Bit G)) * M
  have hc (i : I) : (A k i).coeff g = 0 := by
    unfold A
    rw [Matrix.mul_apply, MonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
    apply Finset.sum_eq_zero
    intro j _
    change (MonoidAlgebra.single 1 (C k j) * M j i).coeff g = 0
    rw [MonoidAlgebra.coeff_single_mul_apply, inv_one, one_mul, h, mul_zero]
  change ((A * D.map (algebraMap Bit (MonoidAlgebra Bit G))) k l).coeff g = 0
  rw [Matrix.mul_apply, MonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
  apply Finset.sum_eq_zero
  intro i _
  change (A k i * MonoidAlgebra.single 1 (D i l)).coeff g = 0
  rw [MonoidAlgebra.coeff_mul_single_apply, inv_one, mul_one, hc, zero_mul]

end LocalMatrices

end QLDPCEncoding
