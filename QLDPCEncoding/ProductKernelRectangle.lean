import QLDPCEncoding.LocalProductRank
import Mathlib.LinearAlgebra.Isomorphisms

/-!
# Completing a rectangle of a product-kernel word

Injective restriction on the two local codes gives coordinate
extensions which fix codewords. Applying those extensions to a
rectangle preserves the product-kernel condition.
-/

namespace QLDPCEncoding

open QEC.Coding
open scoped Classical

noncomputable section

variable {A B C D : Type*} [Fintype A] [Fintype B] [Fintype C] [Fintype D]

private def coordinateRestriction (S : Finset A) : Matrix (↥S) A Bit := by
  classical
  exact Matrix.of fun i j => if j = i.1 then 1 else 0

private theorem coordinateRestriction_apply (S : Finset A) (v : Bits A) (i : ↥S) :
    (coordinateRestriction S).mulVecLin v i = v i.1 := by
  classical
  change (∑ j : A, (if j = i.1 then 1 else 0) * v j) = v i.1
  simp [ite_mul]

omit [Fintype B] in
private theorem coordinateRestriction_left (S : Finset A) (X : Matrix A B Bit) :
    coordinateRestriction S * X = X.submatrix Subtype.val id := by
  apply Matrix.ext
  intro i j
  exact coordinateRestriction_apply S (X.col j) i

omit [Fintype A] in
private theorem coordinateRestriction_right (T : Finset B) (X : Matrix A B Bit) :
    X * (coordinateRestriction T).transpose = X.submatrix id Subtype.val := by
  classical
  apply Matrix.ext
  intro i j
  change (∑ k : B, X i k * (coordinateRestriction T) j k) = X i j.1
  simpa only [mul_comm] using
    (show (∑ k : B, (coordinateRestriction T) j k * X i k) = X i j.1 from
      coordinateRestriction_apply T (X i) j)

private def zeroCoordinateExtension (S : Finset A) : Bits (↥S) →ₗ[Bit] Bits A := by
  classical
  exact
    { toFun := fun v i => if h : i ∈ S then v ⟨i, h⟩ else 0
      map_add' := by
        intro v w
        funext i
        by_cases h : i ∈ S <;> simp [h]
      map_smul' := by
        intro c v
        funext i
        by_cases h : i ∈ S <;> simp [h] }

omit [Fintype C] in
private theorem exists_coordinate_extension (P : Matrix C A Bit) (S : Finset A)
    (hinj : Function.Injective ((coordinateRestriction S).mulVecLin.comp P.mulVecLin.ker.subtype)) :
    ∃ E : Matrix A (↥S) Bit, coordinateRestriction S * E = 1 ∧
      ∀ x ∈ P.mulVecLin.ker, (E * coordinateRestriction S).mulVecLin x = x := by
  classical
  let R := (coordinateRestriction S).mulVecLin
  let U := P.mulVecLin.ker
  let f := R.comp U.subtype
  let L := U.subtype.comp f.leftInverse
  let Z := zeroCoordinateExtension S
  let e := L + Z.comp (LinearMap.id - R.comp L)
  let E := LinearMap.toMatrix' e
  have hE : E.mulVecLin = e := Matrix.toLin'_toMatrix' _
  have hZ (v : Bits (↥S)) : R (Z v) = v := by
    funext i
    change (coordinateRestriction S).mulVecLin (Z v) i = v i
    rw [coordinateRestriction_apply]
    change (if h : i.1 ∈ S then v ⟨i.1, h⟩ else 0) = v i
    rw [dif_pos i.2]
  refine ⟨E, ?_, ?_⟩
  · apply Matrix.toLin'.injective
    change (coordinateRestriction S * E).mulVecLin = (1 : Matrix (↥S) (↥S) Bit).mulVecLin
    rw [Matrix.mulVecLin_mul, hE, Matrix.mulVecLin_one]
    apply LinearMap.ext
    intro v
    change R (L v + Z (v - R (L v))) = v
    rw [map_add, hZ]
    abel
  · intro x hx
    let u : U := ⟨x, hx⟩
    have hL : L (R x) = x := by
      exact congrArg Subtype.val (f.leftInverse_apply_of_inj (LinearMap.ker_eq_bot.mpr hinj) u)
    rw [Matrix.mulVecLin_mul, hE]
    change L (R x) + Z (R x - R (L (R x))) = x
    rw [hL, sub_self, map_zero, add_zero]

private theorem exists_check_factor (P : Matrix C A Bit) (T : Matrix A A Bit)
    (hT : ∀ x ∈ P.mulVecLin.ker, T.mulVecLin x = x) :
    ∃ F : Matrix C C Bit, P * T = F * P := by
  classical
  let f := P.mulVecLin
  let g := f.comp T.mulVecLin
  have hker : f.ker ≤ g.ker := by
    intro x hx
    change f (T.mulVecLin x) = 0
    rw [hT x hx, LinearMap.mem_ker.mp hx]
  let i := f.range.subtype
  let u := (f.ker.liftQ g hker).comp (f.quotKerEquivRange.symm.toLinearMap.comp i.leftInverse)
  let F := LinearMap.toMatrix' u
  have hF : F.mulVecLin = u := Matrix.toLin'_toMatrix' _
  refine ⟨F, Matrix.toLin'.injective ?_⟩
  change (P * T).mulVecLin = (F * P).mulVecLin
  rw [Matrix.mulVecLin_mul, Matrix.mulVecLin_mul, hF]
  apply LinearMap.ext
  intro x
  have hix : i.leftInverse (f x) = f.quotKerEquivRange (Submodule.Quotient.mk x) := by
    have h := f.quotKerEquivRange_apply_mk x
    change i (f.quotKerEquivRange (Submodule.Quotient.mk x)) = f x at h
    rw [← h]
    exact i.leftInverse_apply_of_inj (LinearMap.ker_eq_bot.mpr Subtype.val_injective) _
  change g x = (f.ker.liftQ g hker) (f.quotKerEquivRange.symm (i.leftInverse (f x)))
  rw [hix, LinearEquiv.symm_apply_apply, Submodule.liftQ_apply]

private theorem coordinate_extension_agrees (S : Finset A) (T : Finset B) (X : Matrix A B Bit)
    (E : Matrix A (↥S) Bit) (F : Matrix B (↥T) Bit)
    (hE : coordinateRestriction S * E = 1) (hF : coordinateRestriction T * F = 1) :
    ∀ (i : ↥S) (j : ↥T),
      (E * X.submatrix (fun i : ↥S => i.1) (fun j : ↥T => j.1) * F.transpose) i.1 j.1 = X i.1 j.1 := by
  classical
  let Z := X.submatrix (fun i : ↥S => i.1) (fun j : ↥T => j.1)
  have h : coordinateRestriction S * (E * Z * F.transpose) * (coordinateRestriction T).transpose = Z := by
    calc
      _ = (coordinateRestriction S * E) * Z *
          (coordinateRestriction T * F).transpose := by rw [Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
      _ = Z := by rw [hE, hF, Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one]
  rw [coordinateRestriction_left, coordinateRestriction_right] at h
  intro i j
  exact congrArg (fun M : Matrix (↥S) (↥T) Bit => M i j) h

private theorem coordinate_extension_product_kernel (P : Matrix C A Bit) (Q : Matrix D B Bit)
    (X : Matrix A B Bit) (hX : P * X * Q.transpose = 0) (S : Finset A) (T : Finset B)
    (E : Matrix A (↥S) Bit) (F : Matrix B (↥T) Bit)
    (hE : ∀ x ∈ P.mulVecLin.ker, (E * coordinateRestriction S).mulVecLin x = x)
    (hF : ∀ x ∈ Q.mulVecLin.ker, (F * coordinateRestriction T).mulVecLin x = x) :
    P * (E * X.submatrix (fun i : ↥S => i.1) (fun j : ↥T => j.1) * F.transpose) * Q.transpose = 0 := by
  classical
  obtain ⟨L, hL⟩ := exists_check_factor P (E * coordinateRestriction S) hE
  obtain ⟨R, hR⟩ := exists_check_factor Q (F * coordinateRestriction T) hF
  have hZ : coordinateRestriction S * X * (coordinateRestriction T).transpose =
      X.submatrix (fun i : ↥S => i.1) (fun j : ↥T => j.1) := by
    rw [coordinateRestriction_left, coordinateRestriction_right] <;> rfl
  calc
    _ = (P * (E * coordinateRestriction S)) * X *
        (Q * (F * coordinateRestriction T)).transpose := by
      rw [← hZ, Matrix.transpose_mul, Matrix.transpose_mul]
      simp only [Matrix.mul_assoc]
    _ = L * (P * X * Q.transpose) * R.transpose := by
      rw [hL, hR, Matrix.transpose_mul]
      simp only [Matrix.mul_assoc]
    _ = 0 := by rw [hX, Matrix.mul_zero, Matrix.zero_mul]

private theorem hammingWeight_le_of_agrees_on (S : Finset A) (u v : Bits A)
    (h : ∀ i ∈ S, u i = v i) :
    HammingWeight u ≤ HammingWeight v + (Finset.univ \ S).card := by
  classical
  have hsub : hammingSupport u ⊆ hammingSupport v ∪ (Finset.univ \ S) := by
    intro i hi
    by_cases hs : i ∈ S
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, (h i hs) ▸ (Finset.mem_filter.mp hi).2⟩)
    · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hs⟩)
  exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)

omit [Fintype C] in
private theorem coordinateRestriction_injective_of_distance (P : Matrix C A Bit) (S : Finset A) (d : ℕ)
    (hd : ∀ c ∈ P.mulVecLin.ker, c ≠ 0 → d ≤ HammingWeight c)
    (hS : (Finset.univ \ S).card < d) :
    Function.Injective ((coordinateRestriction S).mulVecLin.comp P.mulVecLin.ker.subtype) := by
  apply LinearMap.ker_eq_bot.mp
  apply eq_bot_iff.mpr
  intro x hx
  change x = 0
  apply Subtype.val_injective
  change x.1 = 0
  by_contra hn
  have hX : (coordinateRestriction S).mulVecLin x.1 = 0 := LinearMap.mem_ker.mp hx
  have hv (i : A) (hi : i ∈ S) : x.1 i = (0 : Bits A) i := by
    rw [← coordinateRestriction_apply S x.1 ⟨i, hi⟩, hX]
    rfl
  have hw := hammingWeight_le_of_agrees_on S x.1 0 hv
  have hzero : HammingWeight (0 : Bits A) = 0 := by simp [HammingWeight, hammingSupport]
  rw [hzero, zero_add] at hw
  exact (not_lt_of_ge ((hd x.1 x.2 hn).trans hw)) hS

private theorem sparseColumnSpan_of_selected (Y : Matrix A B Bit) (T : Finset B) (F : Matrix B (↥T) Bit)
    (hY : Y = (Y * (coordinateRestriction T).transpose) * F.transpose) (weight : ℕ)
    (hw : ∀ j : ↥T, HammingWeight (Y.col j.1) ≤ weight) :
    IsSpannedByLowWeight Y.mulVecLin.range weight := by
  unfold IsSpannedByLowWeight
  apply le_antisymm
  · have hrange : Y.mulVecLin.range ≤ (Y * (coordinateRestriction T).transpose).mulVecLin.range := by
      calc
        _ = ((Y * (coordinateRestriction T).transpose) * F.transpose).mulVecLin.range :=
          congrArg (fun M : Matrix A B Bit => M.mulVecLin.range) hY
        _ ≤ _ := by
          rw [Matrix.mulVecLin_mul]
          exact LinearMap.range_comp_le_range _ _
    refine hrange.trans ?_
    rw [Matrix.range_mulVecLin]
    apply Submodule.span_le.mpr
    rintro _ ⟨j, rfl⟩
    have hj : (Y * (coordinateRestriction T).transpose).col j = Y.col j.1 := by
      rw [coordinateRestriction_right]
      rfl
    rw [hj]
    apply Submodule.subset_span
    refine ⟨?_, hw j⟩
    rw [Matrix.range_mulVecLin]
    exact Submodule.subset_span ⟨j.1, rfl⟩
  · exact Submodule.span_le.mpr fun _ hx => hx.1

omit [Fintype A] in
private theorem coordinate_extension_factor_columns (T : Finset B) (U : Matrix A (↥T) Bit)
    (F : Matrix B (↥T) Bit) (hF : coordinateRestriction T * F = 1) :
    U * F.transpose = (U * F.transpose * (coordinateRestriction T).transpose) * F.transpose := by
  symm
  calc
    _ = U * (coordinateRestriction T * F).transpose * F.transpose := by
      simp only [Matrix.transpose_mul, Matrix.mul_assoc]
    _ = _ := by rw [hF, Matrix.transpose_one, Matrix.mul_one]

/-- A small-rank product-kernel word vanishes on a rectangle with light
retained rows and columns when both local sparse intersection gaps hold. -/
theorem productKernel_light_rectangle_eq_zero (P : Matrix C A Bit) (Q : Matrix D B Bit)
    (X : Matrix A B Bit) (hX : P * X * Q.transpose = 0) (S : Finset A) (T : Finset B)
    (dA dB wA wB k : ℕ)
    (hdA : ∀ c ∈ P.mulVecLin.ker, c ≠ 0 → dA ≤ HammingWeight c)
    (hdB : ∀ c ∈ Q.mulVecLin.ker, c ≠ 0 → dB ≤ HammingWeight c)
    (hS : (Finset.univ \ S).card < dA) (hT : (Finset.univ \ T).card < dB)
    (hcol : ∀ j ∈ T, HammingWeight (X.col j) ≤ wA)
    (hrow : ∀ i ∈ S, HammingWeight (X i) ≤ wB)
    (hGapA : HasSparseIntersectionGap P.mulVecLin.ker (wA + (Finset.univ \ S).card) k)
    (hGapB : HasSparseIntersectionGap Q.mulVecLin.ker (wB + (Finset.univ \ T).card) k)
    (hRank : X.rank ≤ k) : ∀ i ∈ S, ∀ j ∈ T, X i j = 0 := by
  classical
  obtain ⟨E, hE, hFixE⟩ := exists_coordinate_extension P S
    (coordinateRestriction_injective_of_distance P S dA hdA hS)
  obtain ⟨F, hF, hFixF⟩ := exists_coordinate_extension Q T
    (coordinateRestriction_injective_of_distance Q T dB hdB hT)
  let Z := X.submatrix (fun i : ↥S => i.1) (fun j : ↥T => j.1)
  let Y := E * Z * F.transpose
  have hAgree (i : ↥S) (j : ↥T) : Y i.1 j.1 = X i.1 j.1 :=
    coordinate_extension_agrees S T X E F hE hF i j
  have hYr : Y.rank ≤ k := by
    calc
      _ ≤ (E * Z).rank := Matrix.rank_mul_le_left _ _
      _ ≤ Z.rank := Matrix.rank_mul_le_right _ _
      _ ≤ X.rank := Matrix.rank_submatrix_le _ _ _
      _ ≤ k := hRank
  have hYt : Y.transpose = (F * Z.transpose) * E.transpose := by
    simp only [Y, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
  have hSparseA : IsSpannedByLowWeight Y.mulVecLin.range (wA + (Finset.univ \ S).card) := by
    apply sparseColumnSpan_of_selected Y T F (coordinate_extension_factor_columns T (E * Z) F hF)
    intro j
    exact (hammingWeight_le_of_agrees_on S (Y.col j.1) (X.col j.1) (fun i hi => hAgree ⟨i, hi⟩ j)).trans
      (Nat.add_le_add_right (hcol j.1 j.2) _)
  have hSparseB : IsSpannedByLowWeight Y.transpose.mulVecLin.range (wB + (Finset.univ \ T).card) := by
    apply sparseColumnSpan_of_selected Y.transpose S E (by
      rw [hYt]
      exact coordinate_extension_factor_columns S (F * Z.transpose) E hE)
    intro i
    exact (hammingWeight_le_of_agrees_on T (Y.transpose.col i.1) (X i.1)
      (fun j hj => hAgree i ⟨j, hj⟩)).trans (Nat.add_le_add_right (hrow i.1 i.2) _)
  have hZero := productKernel_eq_zero_of_sparse_spans P Q Y
    (coordinate_extension_product_kernel P Q X hX S T E F hFixE hFixF) _ _ k hYr hGapA hGapB hSparseA hSparseB
  intro i hi j hj
  exact (hAgree ⟨i, hi⟩ ⟨j, hj⟩).symm.trans (congrArg (fun M : Matrix A B Bit => M i j) hZero)

end

end QLDPCEncoding
