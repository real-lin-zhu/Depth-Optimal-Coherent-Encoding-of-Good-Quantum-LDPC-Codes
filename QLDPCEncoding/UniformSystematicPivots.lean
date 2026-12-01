import QLDPCEncoding.NativeOrderedTerms

/-!
# One choice of pivot labels and local normalization at every level

The augmented shifted block is a binary matrix depending only on the
local check, the label involution and the selected columns. The pivot
over each finite two-group can therefore use the same two label
embeddings and local change as the first level.
-/

namespace QLDPCEncoding

open OrderedTranslationTerms (normalized_augmentation)

variable {A J : Type} [Fintype A] [Fintype J] [DecidableEq A] [DecidableEq J]

section Transfer

variable {G G' : Type} [Group G] [Group G'] [Fintype G']
  {H : Matrix J A Bit} {L : PairedLabels A G}

/-- Changing the finite two-group preserves the admissibility of the
chosen local data if the inverse-label permutation stays fixed. -/
theorem SystematicNativePivot.exists_same_localData (P : SystematicNativePivot L H)
    (L' : PairedLabels A G') (hl : L'.inverse = L.inverse) (hG' : IsPGroup 2 G') :
    ∃ Q : SystematicNativePivot L' H,
      Q.first = P.first ∧ Q.second = P.second ∧ Q.localChange = P.localChange := by
  let B := P.localChange.val.submatrix id P.second
  let M := normalizedShiftedBlock L' H B
  let U := Units.map (augmentation (E := G)).toRingHom.mapMatrix.toMonoidHom P.pivot
  have hM : U.val = M.map (augmentation (E := G')) := by
    change P.pivot.val.map (augmentation (E := G)) =
      (normalizedShiftedBlock L' H B).map (augmentation (E := G'))
    rw [P.pivot_eq, normalized_augmentation, normalized_augmentation, hl]
  obtain ⟨V, hV⟩ := (isUnit_iff_isUnit_augmentation hG' M).mpr ⟨U, hM⟩
  exact ⟨⟨P.first, P.second, P.disjoint, P.localChange, P.first_eq, P.fixes_complement, V, hV⟩,
    rfl, rfl, rfl⟩

theorem SystematicNativePivot.exists_localInverse (P : SystematicNativePivot L H) :
    ∃ N : Matrix J J Bit,
      N * ((H.submatrix id L.inverse) * P.localChange.val.submatrix id P.second) = 1 := by
  let U := Units.map (augmentation (E := G)).toRingHom.mapMatrix.toMonoidHom P.pivot
  have hU : U.val = (H.submatrix id L.inverse) * P.localChange.val.submatrix id P.second := by
    change P.pivot.val.map (augmentation (E := G)) = _
    rw [P.pivot_eq, normalized_augmentation]
  exact ⟨(U⁻¹).val, hU ▸ Units.inv_mul U⟩

end Transfer

theorem exists_uniform_systematicPivots {G : ℕ → Type}
    [∀ t, Group (G t)] [∀ t, Fintype (G t)]
    (labels : ∀ t, PairedLabels A (G t)) (H : Matrix J A Bit)
    (hG : ∀ t, IsPGroup 2 (G t)) (hinv : ∀ t, (labels t).inverse = (labels 0).inverse)
    (hrank : Function.Surjective (augmentedEndpointStack (labels 0) H).mulVec) :
    ∃ (first second : J ↪ A) (localChange : (Matrix A A Bit)ˣ) (N : Matrix J J Bit),
      ∀ t, ∃ P : SystematicNativePivot (labels t) H,
        P.first = first ∧ P.second = second ∧ P.localChange = localChange ∧
        N * ((H.submatrix id (labels t).inverse) * P.localChange.val.submatrix id P.second) = 1 := by
  obtain ⟨P⟩ := exists_systematicNativePivot (hG 0) (labels 0) H hrank
  obtain ⟨N, hN⟩ := P.exists_localInverse
  refine ⟨P.first, P.second, P.localChange, N, ?_⟩
  intro t
  obtain ⟨Q, hf, hs, hc⟩ := P.exists_same_localData (labels t) (hinv t) (hG t)
  refine ⟨Q, hf, hs, hc, ?_⟩
  rw [hinv t, hs, hc]
  exact hN

end QLDPCEncoding
