import QLDPCEncoding.IdentifiedEndpoints
import QLDPCEncoding.NativeEndpointRank
import QLDPCEncoding.RegularLineProjection

/-!
# Normalization of the actual labelled endpoint stacks

Full augmented rank supplies changes of basis over the two regular
algebras. The two independent pivot selections preserve the physical
free labels, and the two changes commute in the shared face address.
-/

namespace QLDPCEncoding

noncomputable section

open scoped Matrix

section Normalization

variable {A B C D G : Type} [Group G]
  [Fintype A] [Fintype B] [Fintype C] [Fintype D] [Fintype G]
  [DecidableEq A] [DecidableEq B] [DecidableEq C] [DecidableEq D]

variable (L : PairedLabels A G) (R : PairedLabels B G) (H : Matrix C A Bit) (J : Matrix D B Bit)

theorem rightRegularLine_rightGroupStack_apply
    (x : Line B G) (h : Bool) (d : D) (g : G) :
    rightRegularLine (leftGroupStack R.reverseTranslations J) x ((h, d), g) =
      R.rightEndpoint J h x (d, g) := by
  change regularLine (leftGroupStack R.reverseTranslations J) (reverseAddress x) ((h, d), g⁻¹) = _
  rw [regularLine_leftGroupStack_apply]
  cases h
  · change (∑ b, J d b * x (b, (g⁻¹)⁻¹)) = ∑ b, J d b * x (b, g)
    simp only [inv_inv]
  · rw [PairedLabels.leftEndpoint_shifted_apply, PairedLabels.rightEndpoint_shifted_apply]
    simp [PairedLabels.reverseTranslations]

/-- Separated physical endpoints whose two regular changes can be used
in the shared-address CSS normal form. -/
structure NativeNormalization where
  left : IdentifiedEndpoints (L.leftEndpoint H)
  right : IdentifiedEndpoints (R.rightEndpoint J)
  commute : SeparatedEndpoints.CrossCommute left.separated right.separated

/-- The two augmented rank tests suffice for the actual normalized face
construction, including cross-commutation and the free-label property. -/
theorem exists_nativeNormalization (hG : IsPGroup 2 G)
    (hH : Function.Surjective (augmentedEndpointStack L H).mulVec)
    (hJ : Function.Surjective (augmentedEndpointStack R J).mulVec) :
    Nonempty (NativeNormalization L R H J) := by
  obtain ⟨leftCols, _, ⟨ML, rfl⟩, hML, hMLFree⟩ :=
    stacked_pivots_fix_complement hG (leftGroupStack L H) (by rwa [leftGroupStack_augmentation])
  obtain ⟨rightCols, _, ⟨MR, rfl⟩, hMR, hMRFree⟩ :=
    stacked_pivots_fix_complement hG (leftGroupStack R.reverseTranslations J)
      (by rw [leftGroupStack_augmentation]; exact hJ)
  let QL := regularLineUnit ML
  let QR := rightRegularLineUnit MR
  have hL (i : Bool) (x : Line A G) (c : C) (g : G) :
      L.leftEndpoint H i (QL x) (c, g) = x (leftCols (i, c), g) := by
    rw [← regularLine_leftGroupStack_apply L H (QL x),
      show QL x = regularLine ML.val x from rfl,
      ← LinearMap.comp_apply, ← regularLine_mul, hML, regularLine_pivotProjection_apply]
  have hR (i : Bool) (x : Line B G) (d : D) (g : G) :
      R.rightEndpoint J i (QR x) (d, g) = x (rightCols (i, d), g) := by
    rw [← rightRegularLine_rightGroupStack_apply R J (QR x),
      show QR x = rightRegularLine MR.val x from rfl,
      ← LinearMap.comp_apply, ← rightRegularLine_mul, hMR, rightRegularLine_pivotProjection_apply]
  have hfL (a : A) (ha : a ∉ Set.range leftCols) (x : Line A G) (g : G) :
      QL x (a, g) = x (a, g) :=
    regularLine_apply_of_identity_row ML.val a (hMLFree a ha) x g
  have hfR (b : B) (hb : b ∉ Set.range rightCols) (x : Line B G) (g : G) :
      QR x (b, g) = x (b, g) := by
    change regularLine MR.val (reverseAddress x) (b, g⁻¹) = x (b, g)
    rw [regularLine_apply_of_identity_row MR.val b (hMRFree b hb), reverseAddress_apply, inv_inv]
  let left := identifyEndpoints (L.leftEndpoint H) leftCols QL hL hfL
  let right := identifyEndpoints (R.rightEndpoint J) rightCols QR hR hfR
  have hLeft (i : Bool) :
      ∃ M : Matrix (left.separated.pivot i) A (MonoidAlgebra Bit G),
        left.separated.endpoint i = regularLine M := by
    refine ⟨(leftGroupStack L H).submatrix (fun a => (i, (left.labels i).symm a)) id, ?_⟩
    rw [left.endpoint_eq]
    apply LinearMap.ext
    intro x
    funext ⟨a, g⟩
    change L.leftEndpoint H i x ((left.labels i).symm a, g) = _
    rw [← regularLine_leftGroupStack_apply L H]
    rfl
  have hRight (i : Bool) :
      ∃ M : Matrix (right.separated.pivot i) B (MonoidAlgebra Bit G),
        right.separated.endpoint i = rightRegularLine M := by
    refine ⟨(leftGroupStack R.reverseTranslations J).submatrix
      (fun b => (i, (right.labels i).symm b)) id, ?_⟩
    rw [right.endpoint_eq]
    apply LinearMap.ext
    intro x
    funext ⟨b, g⟩
    change R.rightEndpoint J i x ((right.labels i).symm b, g) = _
    rw [← rightRegularLine_rightGroupStack_apply R J]
    rfl
  have hQL : left.separated.changeOfBasis.symm.toLinearMap = regularLine (ML⁻¹).val := rfl
  have hQR : right.separated.changeOfBasis.symm.toLinearMap = rightRegularLine (MR⁻¹).val := rfl
  refine ⟨⟨left, right, ?_⟩⟩
  constructor
  · intro i
    obtain ⟨M, hM⟩ := hLeft i
    obtain ⟨MT, hMT⟩ := transpose_regularLine M
    rw [hM, hMT, hQR]
    exact (regularLines_commute MT (MR⁻¹).val).symm
  · intro i
    obtain ⟨M, hM⟩ := hRight i
    obtain ⟨MT, hMT⟩ := transpose_rightRegularLine M
    rw [hM, hMT, hQL]
    exact regularLines_commute (ML⁻¹).val MT
  · obtain ⟨MT, hMT⟩ := transpose_rightRegularLine MR.val
    rw [show right.separated.changeOfBasis.toLinearMap = rightRegularLine MR.val from rfl, hMT, hQL]
    exact regularLines_commute (ML⁻¹).val MT

end Normalization

end

end QLDPCEncoding
