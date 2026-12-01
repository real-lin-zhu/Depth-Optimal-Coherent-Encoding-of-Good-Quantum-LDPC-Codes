import QLDPCEncoding.CongruenceShearGeometry

/-!
# Concentration under almost-invariant shears

The two disjoint images give a mass inequality for each part of the
small square. The sum bounds the nontrivial frequency mass by the
mass outside that square and the four reindexing errors.
-/

namespace QLDPCEncoding.CongruenceSeed

open scoped Classical

private theorem mass_le_of_two_images {X : Type*} [DecidableEq X] (mu : X → ℝ) (hmu : ∀ x, 0 ≤ mu x)
    (S T : Finset X) (f g : Equiv.Perm X) (epsilon : ℝ)
    (hf : S.image f ⊆ T) (hg : S.image g ⊆ T) (hd : Disjoint (S.image f) (S.image g))
    (hF : ∑ x ∈ S, mu x ≤ (∑ x ∈ S.image f, mu x) + epsilon)
    (hG : ∑ x ∈ S, mu x ≤ (∑ x ∈ S.image g, mu x) + epsilon) :
    2 * (∑ x ∈ S, mu x) ≤ (∑ x ∈ T, mu x) + 2 * epsilon := by
  have hUnion : (∑ x ∈ S.image f, mu x) + (∑ x ∈ S.image g, mu x) ≤ ∑ x ∈ T, mu x := by
    rw [← Finset.sum_union hd]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.union_subset hf hg) (fun x _ _ => hmu x)
  linarith only [hF, hG, hUnion]

variable {m : ℕ} [NeZero m]

/-- Almost invariance under the four shears excludes concentration
on nontrivial frequencies in the small square. -/
theorem nontrivialFrequencyMass_le_of_shear_errors (mu : ZMod m × ZMod m → ℝ)
    (hmu : ∀ p, 0 ≤ mu p) (epsilon : ℝ)
    (hVert : ∀ a : ℤ, a = 4 ∨ a = -4 → ∀ S : Finset (ZMod m × ZMod m),
      (∑ p ∈ S, mu p) ≤ (∑ p ∈ S.image (verticalFrequencyShear a), mu p) + epsilon)
    (hHor : ∀ a : ℤ, a = 4 ∨ a = -4 → ∀ S : Finset (ZMod m × ZMod m),
      (∑ p ∈ S, mu p) ≤ (∑ p ∈ S.image (horizontalFrequencyShear a), mu p) + epsilon) :
    (∑ p ∈ Finset.univ.filter (fun p : ZMod m × ZMod m => p ≠ (0, 0)), mu p) ≤
      2 * (∑ p ∈ Finset.univ.filter (fun p : ZMod m × ZMod m => ¬ NearZeroFrequency p), mu p) + 4 * epsilon := by
  classical
  let X := ZMod m × ZMod m
  let hor := (Finset.univ : Finset X).filter IsHorizontalFrequency
  let vert := (Finset.univ : Finset X).filter IsVerticalFrequency
  let nearH := (Finset.univ : Finset X).filter (fun p => NearZeroFrequency p ∧ IsHorizontalFrequency p)
  let nearV := (Finset.univ : Finset X).filter (fun p => NearZeroFrequency p ∧ IsVerticalFrequency p)
  let outside := (Finset.univ : Finset X).filter (fun p => ¬ NearZeroFrequency p)
  let nonzero := (Finset.univ : Finset X).filter (fun p => p ≠ (0, 0))
  let mass (S : Finset X) := ∑ p ∈ S, mu p
  have hHV (a : ℤ) (ha : a = 4 ∨ a = -4) : nearH.image (verticalFrequencyShear a) ⊆ vert := by
    intro x hx
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hx
    have ht := (Finset.mem_filter.mp hp).2
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _, ?_⟩
    obtain ⟨hplus, hminus⟩ := verticalFrequencyShears_send_horizontal ht.1 ht.2
    rcases ha with rfl | rfl
    · exact hplus
    · exact hminus
  have hVH (a : ℤ) (ha : a = 4 ∨ a = -4) : nearV.image (horizontalFrequencyShear a) ⊆ hor := by
    intro x hx
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hx
    have ht := (Finset.mem_filter.mp hp).2
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _, ?_⟩
    obtain ⟨hplus, hminus⟩ := horizontalFrequencyShears_send_vertical ht.1 ht.2
    rcases ha with rfl | rfl
    · exact hplus
    · exact hminus
  have hHdisj : Disjoint (nearH.image (verticalFrequencyShear 4)) (nearH.image (verticalFrequencyShear (-4))) := by
    apply Finset.disjoint_left.mpr
    intro x hx hy
    obtain ⟨p, hp, heq⟩ := Finset.mem_image.mp hx
    obtain ⟨q, hq, heq'⟩ := Finset.mem_image.mp hy
    have hP := (Finset.mem_filter.mp hp).2
    have hQ := (Finset.mem_filter.mp hq).2
    exact verticalFrequencyShears_ne hP.1 hQ.1 hP.2 hQ.2 (heq.trans heq'.symm)
  have hVdisj : Disjoint (nearV.image (horizontalFrequencyShear 4)) (nearV.image (horizontalFrequencyShear (-4))) := by
    apply Finset.disjoint_left.mpr
    intro x hx hy
    obtain ⟨p, hp, heq⟩ := Finset.mem_image.mp hx
    obtain ⟨q, hq, heq'⟩ := Finset.mem_image.mp hy
    have hP := (Finset.mem_filter.mp hp).2
    have hQ := (Finset.mem_filter.mp hq).2
    exact horizontalFrequencyShears_ne hP.1 hQ.1 hP.2 hQ.2 (heq.trans heq'.symm)
  have hH : 2 * mass nearH ≤ mass vert + 2 * epsilon :=
    mass_le_of_two_images mu hmu nearH vert _ _ epsilon (hHV _ (.inl rfl)) (hHV _ (.inr rfl)) hHdisj
      (hVert _ (.inl rfl) nearH) (hVert _ (.inr rfl) nearH)
  have hV : 2 * mass nearV ≤ mass hor + 2 * epsilon :=
    mass_le_of_two_images mu hmu nearV hor _ _ epsilon (hVH _ (.inl rfl)) (hVH _ (.inr rfl)) hVdisj
      (hHor _ (.inl rfl) nearV) (hHor _ (.inr rfl) nearV)
  have hFullDisj : Disjoint hor vert := by
    apply Finset.disjoint_left.mpr
    intro p hp hq
    exact horizontal_vertical_disjoint (Finset.mem_filter.mp hp).2 (Finset.mem_filter.mp hq).2
  have hPartition : mass nonzero = mass hor + mass vert := by
    have hsets : hor ∪ vert = nonzero := by
      ext p
      simp only [hor, vert, nonzero, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      exact horizontal_or_vertical_iff_ne_zero p
    dsimp only [mass]
    rw [← hsets, Finset.sum_union hFullDisj]
  have hNearDisj : Disjoint nearH nearV := by
    apply Finset.disjoint_left.mpr
    intro p hp hq
    exact horizontal_vertical_disjoint (Finset.mem_filter.mp hp).2.2 (Finset.mem_filter.mp hq).2.2
  have hOutsideDisj : Disjoint (nearH ∪ nearV) outside := by
    apply Finset.disjoint_left.mpr
    intro p hp hq
    have hfar := (Finset.mem_filter.mp hq).2
    rcases Finset.mem_union.mp hp with hp | hp
    · exact hfar (Finset.mem_filter.mp hp).2.1
    · exact hfar (Finset.mem_filter.mp hp).2.1
  have hCover : nonzero ⊆ nearH ∪ nearV ∪ outside := by
    intro p hp
    apply Finset.mem_union.mpr
    by_cases hn : NearZeroFrequency p
    · left
      exact Finset.mem_union.mpr (Or.imp
        (fun hh => Finset.mem_filter.mpr ⟨Finset.mem_univ _, hn, hh⟩)
        (fun hv => Finset.mem_filter.mpr ⟨Finset.mem_univ _, hn, hv⟩)
        ((horizontal_or_vertical_iff_ne_zero p).mpr (Finset.mem_filter.mp hp).2))
    · exact Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hn⟩)
  have hMass : mass nonzero ≤ mass nearH + mass nearV + mass outside := by
    have h : mass nonzero ≤ mass (nearH ∪ nearV ∪ outside) :=
      Finset.sum_le_sum_of_subset_of_nonneg hCover (fun p _ _ => hmu p)
    dsimp only [mass] at h ⊢
    rwa [Finset.sum_union hOutsideDisj, Finset.sum_union hNearDisj] at h
  change mass nonzero ≤ 2 * mass outside + 4 * epsilon
  linarith only [hH, hV, hPartition, hMass]

end QLDPCEncoding.CongruenceSeed
