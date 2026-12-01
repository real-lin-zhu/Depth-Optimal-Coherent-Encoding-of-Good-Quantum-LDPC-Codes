import QLDPCEncoding.NativeEndpointRank
import QLDPCEncoding.RightTranslationLayers
import QLDPCEncoding.SparseInverse
import QLDPCEncoding.TranslationTerms

/-!
# Native translation descriptors and their costs

Local changes of label basis on either side of a shifted endpoint keep
all translations in the original generator list. This bounds the round
and load descriptors before any address expansion.
-/

namespace QLDPCEncoding

open scoped Matrix

noncomputable section

variable {A G I J : Type} [Group G] [Fintype G] [DecidableEq G]
  [Fintype A] [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

/-- The shifted endpoint after reading the columns of a local change of basis. -/
def normalizedShiftedBlock (L : PairedLabels A G) (H : Matrix J A Bit) (C : Matrix A I Bit) :
    Matrix J I (MonoidAlgebra Bit G) :=
  (leftGroupStack L H).submatrix (fun j => (true, j)) id *
    C.map (algebraMap Bit (MonoidAlgebra Bit G))

theorem normalizedShiftedBlock_terms_le (L : PairedLabels A G) (H : Matrix J A Bit)
    (C : Matrix A I Bit) (N : Matrix J J Bit) :
    (translationTerms (N.map (algebraMap Bit (MonoidAlgebra Bit G)) *
      normalizedShiftedBlock L H C : Matrix J I (MonoidAlgebra Bit G))).length ≤
      Fintype.card J * Fintype.card I * Fintype.card A := by
  let s := (Finset.univ : Finset A).image L.generator
  have hs : s.card ≤ Fintype.card A := by
    simpa only [Finset.card_univ] using
      (Finset.card_image_le (s := (Finset.univ : Finset A)) (f := L.generator))
  refine (length_translationTerms_le _ s ?_).trans (Nat.mul_le_mul_left _ hs)
  intro j i g hg
  unfold normalizedShiftedBlock
  rw [← Matrix.mul_assoc]
  apply coeff_zero_after_local_changes
  intro c a
  have h : L.generator a ≠ g := fun he => hg (he ▸ Finset.mem_image_of_mem L.generator (Finset.mem_univ a))
  change (MonoidAlgebra.single (L.generator a) (H c (L.inverse a))).coeff g = 0
  simp [Finsupp.single_apply, h]

namespace CNOTProgram

/-- Generate one matching for each surviving round or load coefficient. -/
def translationInverseAdder (M : (Matrix J J (MonoidAlgebra Bit G))ˣ)
    (W : Matrix J I (MonoidAlgebra Bit G)) (T : ℕ) : CNOTProgram (I × G) (J × G) :=
  let N := inverseAugmentationUnit M
  inverseAdder (translationLayers (translationTerms (N.val * M.val)))
    (translationLayers (translationTerms (N.val * W))) T

theorem run_translationInverseAdder (M : (Matrix J J (MonoidAlgebra Bit G))ˣ)
    (W : Matrix J I (MonoidAlgebra Bit G)) (hG : IsPGroup 2 G) (j : ℕ)
    (h : inversePeriodBound G (Fintype.card J) (2 ^ j))
    (x : Line I G) (y : Line J G) (w : Line J G × Line J G) :
    run (translationInverseAdder M W (2 ^ j)) (x, y, w) =
      (x, y + regularLine (M⁻¹).val (regularLine W x), w) := by
  let N := inverseAugmentationUnit M
  let U := translationLayers (translationTerms (N.val * M.val))
  let V := translationLayers (translationTerms (N.val * W))
  have hU : U.linear = (regularLineUnit N).toLinearMap * (regularLineUnit M).toLinearMap := by
    dsimp only [U]
    rw [translationLayers_regularLine, sum_translationTerms_matrix, regularLine_mul]
    rfl
  have hV : V.linear = (regularLineUnit N).toLinearMap.comp (regularLine W) := by
    dsimp only [V]
    rw [translationLayers_regularLine, sum_translationTerms_matrix, regularLine_mul]
    rfl
  have hp : U.linear ^ (2 ^ j : ℕ) = 1 := by
    rw [hU]
    exact regularLine_inverseAugmentation_period M hG j h
  exact run_inverseAdder_exact (regularLineUnit M) (regularLineUnit N) (regularLine W) U V j
    hU hV hp x y w

/-- The right-regular program uses the same descriptors at inverted addresses. -/
def rightTranslationInverseAdder (M : (Matrix J J (MonoidAlgebra Bit G))ˣ)
    (W : Matrix J I (MonoidAlgebra Bit G)) (T : ℕ) : CNOTProgram (I × G) (J × G) :=
  let N := inverseAugmentationUnit M
  inverseAdder (rightTranslationLayers (translationTerms (N.val * M.val)))
    (rightTranslationLayers (translationTerms (N.val * W))) T

theorem run_rightTranslationInverseAdder (M : (Matrix J J (MonoidAlgebra Bit G))ˣ)
    (W : Matrix J I (MonoidAlgebra Bit G)) (hG : IsPGroup 2 G) (j : ℕ)
    (h : inversePeriodBound G (Fintype.card J) (2 ^ j))
    (x : Line I G) (y : Line J G) (w : Line J G × Line J G) :
    run (rightTranslationInverseAdder M W (2 ^ j)) (x, y, w) =
      (x, y + rightRegularLine (M⁻¹).val (rightRegularLine W x), w) := by
  let N := inverseAugmentationUnit M
  let U := rightTranslationLayers (translationTerms (N.val * M.val))
  let V := rightTranslationLayers (translationTerms (N.val * W))
  have hU : U.linear = (rightRegularLineUnit N).toLinearMap * (rightRegularLineUnit M).toLinearMap := by
    dsimp only [U]
    rw [rightTranslationLayers_regularLine, sum_translationTerms_matrix, rightRegularLine_mul]
    rfl
  have hV : V.linear = (rightRegularLineUnit N).toLinearMap.comp (rightRegularLine W) := by
    dsimp only [V]
    rw [rightTranslationLayers_regularLine, sum_translationTerms_matrix, rightRegularLine_mul]
    rfl
  have hp : U.linear ^ (2 ^ j : ℕ) = 1 := by
    rw [hU]
    exact rightRegularLine_inverseAugmentation_period M hG j h
  exact run_inverseAdder_exact (rightRegularLineUnit M) (rightRegularLineUnit N) (rightRegularLine W) U V j
    hU hV hp x y w

theorem rightTranslationInverseAdder_same_cost (M : (Matrix J J (MonoidAlgebra Bit G))ˣ)
    (W : Matrix J I (MonoidAlgebra Bit G)) (T : ℕ) :
    (rightTranslationInverseAdder M W T).gateCount = (translationInverseAdder M W T).gateCount ∧
    (rightTranslationInverseAdder M W T).length = (translationInverseAdder M W T).length := by
  unfold rightTranslationInverseAdder translationInverseAdder
  constructor
  · simp only [gateCount_inverseAdder, rightTranslationLayers_gateCount]
  · simp only [depth_inverseAdder, rightTranslationLayers_length, translationLayers_length]

theorem translationInverseAdder_resources (L : PairedLabels A G) (H : Matrix J A Bit)
    (Cp : Matrix A J Bit) (Cf : Matrix A I Bit) (M : (Matrix J J (MonoidAlgebra Bit G))ˣ)
    (hM : M.val = normalizedShiftedBlock L H Cp) (T : ℕ) :
    let W := normalizedShiftedBlock L H Cf
    let cU := Fintype.card J * Fintype.card J * Fintype.card A
    let cV := Fintype.card J * Fintype.card I * Fintype.card A
    (translationInverseAdder M W T).gateCount ≤
      (4 * T * cU + 2 * cV + 2 * Fintype.card J) * Fintype.card G ∧
    (translationInverseAdder M W T).length ≤ 4 * T * cU + 2 * cV + 2 := by
  let N := inverseAugmentationUnit M
  let B : Matrix J J Bit := ((Units.map (augmentation (E := G)).toRingHom.mapMatrix.toMonoidHom M)⁻¹).val
  have hN : N.val = B.map (algebraMap Bit (MonoidAlgebra Bit G)) := rfl
  have hU := normalizedShiftedBlock_terms_le L H Cp B
  have hV := normalizedShiftedBlock_terms_le L H Cf B
  rw [← hN, ← hM] at hU
  rw [← hN] at hV
  dsimp only
  constructor
  · unfold translationInverseAdder
    rw [gateCount_translation_inverseAdder]
    exact Nat.mul_le_mul_right _ (Nat.add_le_add_right
      (Nat.add_le_add (Nat.mul_le_mul_left _ hU) (Nat.mul_le_mul_left _ hV)) _)
  · unfold translationInverseAdder
    rw [depth_inverseAdder, translationLayers_length, translationLayers_length]
    exact Nat.add_le_add_right (Nat.add_le_add (Nat.mul_le_mul_left _ hU) (Nat.mul_le_mul_left _ hV)) _

end CNOTProgram

end

end QLDPCEncoding
