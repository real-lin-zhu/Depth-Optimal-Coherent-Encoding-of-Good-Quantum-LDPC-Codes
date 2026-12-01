import QLDPCEncoding.OrderedTranslationTerms
import QLDPCEncoding.SystematicNativePivot

/-!
# Coefficients of the normalized native pivot and load

Compute the scalar weight of each local generator before scanning its
address. The same scan supplies the round matrix and the load matrix,
using the second-pivot columns and their complement respectively.
-/

namespace QLDPCEncoding.OrderedTranslationTerms

def enumerate {n : ℕ} {A : Type*} (order : Fin n ≃ A) : List A :=
  (List.finRange n).map order

theorem enumerate_nodup {n : ℕ} {A : Type*} (order : Fin n ≃ A) :
    (enumerate order).Nodup :=
  (List.nodup_finRange n).map order.injective

theorem mem_enumerate {n : ℕ} {A : Type*} (order : Fin n ≃ A) (a : A) :
    a ∈ enumerate order :=
  List.mem_map.mpr ⟨order.symm a, List.mem_finRange _, order.apply_symm_apply _⟩

private theorem sum_enumerate {n : ℕ} {A R : Type*} [Fintype A] [DecidableEq A] [AddCommMonoid R]
    (order : Fin n ≃ A) (f : A → R) : ((enumerate order).map f).sum = ∑ a, f a := by
  have h : (enumerate order).toFinset = Finset.univ := by
    ext a
    simp [mem_enumerate order a]
  rw [← List.sum_toFinset _ (enumerate_nodup order), h]

variable {A I J X : Type} [DecidableEq X]
variable {a i j : ℕ}

def shiftedWeight (rows : List J) (flip : A → A) (N : Matrix J J Bit) (H : Matrix J A Bit)
    (C : Matrix A I Bit) (k : J) (l : I) (u : A) : Bit :=
  (rows.map (fun v => N k v * H v (flip u))).sum * C u l

def shiftedTerms (rowOrder : Fin j ≃ J) (columnOrder : Fin i ≃ I) (labelOrder : Fin a ≃ A)
    (generator : A → X) (flip : A → A) (N : Matrix J J Bit) (H : Matrix J A Bit)
    (C : Matrix A I Bit) : List (TranslationTerm I J X) :=
  terms (enumerate rowOrder) (enumerate columnOrder) (enumerate labelOrder) generator
    (shiftedWeight (enumerate rowOrder) flip N H C)

section Compare

variable {G : Type} [Group G] [Fintype G] [DecidableEq G]
  [Fintype A] [Fintype J] [Fintype I] [DecidableEq A] [DecidableEq J] [DecidableEq I]

omit [Fintype G] [DecidableEq G] [Fintype J] [Fintype I] [DecidableEq A] [DecidableEq J] [DecidableEq I] in
theorem normalized_augmentation (L : PairedLabels A G) (H : Matrix J A Bit)
    (C : Matrix A I Bit) :
    (normalizedShiftedBlock L H C).map (augmentation (E := G)) = H.submatrix id L.inverse * C := by
  rw [normalizedShiftedBlock, Matrix.map_mul]
  congr 1
  · apply Matrix.ext
    intro j a
    change augmentation (MonoidAlgebra.single (L.generator a) (H j (L.inverse a))) = _
    simp [augmentation, MonoidAlgebra.lift_single, Matrix.submatrix]
  · apply Matrix.ext
    intro a i
    exact (augmentation (E := G)).commutes (C a i)

omit [Fintype G] [Fintype I] [DecidableEq A] [DecidableEq J] [DecidableEq I] in
private theorem normalized_coeff (L : PairedLabels A G) (N : Matrix J J Bit) (H : Matrix J A Bit)
    (C : Matrix A I Bit) (k : J) (l : I) (g : G) :
    ((N.map (algebraMap Bit (MonoidAlgebra Bit G)) * normalizedShiftedBlock L H C) k l).coeff g =
      ∑ a, if L.generator a = g then (∑ u, N k u * H u (L.inverse a)) * C a l else 0 := by
  change (∑ u, MonoidAlgebra.single 1 (N k u) *
    (∑ a, MonoidAlgebra.single (L.generator a) (H u (L.inverse a)) *
      MonoidAlgebra.single 1 (C a l))).coeff g = _
  simp only [Finset.mul_sum, MonoidAlgebra.single_mul_single, one_mul, mul_one,
    MonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  by_cases h : L.generator a = g
  · simp [h, Finset.sum_mul, mul_assoc]
  · simp [h]

omit [Fintype G] in
theorem decoded_shiftedTerms_perm (L : PairedLabels A G) (decode : X ≃ G)
    (rowOrder : Fin j ≃ J) (columnOrder : Fin i ≃ I) (labelOrder : Fin a ≃ A)
    (generator : A → X) (hgen : ∀ a, decode (generator a) = L.generator a)
    (N : Matrix J J Bit) (H : Matrix J A Bit) (C : Matrix A I Bit) :
    ((shiftedTerms rowOrder columnOrder labelOrder generator L.inverse N H C).map (decodeTerm decode)).Perm
      (translationTerms (N.map (algebraMap Bit (MonoidAlgebra Bit G)) * normalizedShiftedBlock L H C)) := by
  apply decoded_terms_perm _ _ _ _ _ (enumerate_nodup rowOrder) (enumerate_nodup columnOrder)
    (mem_enumerate rowOrder) (mem_enumerate columnOrder)
  intro k l g
  rw [normalized_coeff, coefficient, sum_enumerate]
  apply Finset.sum_congr rfl
  intro b _
  simp only [shiftedWeight, sum_enumerate, ← hgen b, decode.injective.eq_iff]

variable {L : PairedLabels A G} {H : Matrix J A Bit}

omit [Fintype G] [DecidableEq G] in
/-- The inverse augmentation matrix can be fixed from the local label data. -/
theorem inverseAugmentation_eq_of_local (P : SystematicNativePivot L H) (N : Matrix J J Bit)
    (hinv : N * ((H.submatrix id L.inverse) * P.localChange.val.submatrix id P.second) = 1) :
    N.map (algebraMap Bit (MonoidAlgebra Bit G)) = (inverseAugmentationUnit P.pivot).val := by
  let U := Units.map (augmentation (E := G)).toRingHom.mapMatrix.toMonoidHom P.pivot
  have hU : U.val = (H.submatrix id L.inverse) * P.localChange.val.submatrix id P.second := by
    change P.pivot.val.map (augmentation (E := G)) = _
    rw [P.pivot_eq, normalized_augmentation]
  have hN : N = (U⁻¹).val := calc
    N = (N * U.val) * (U⁻¹).val := by rw [Matrix.mul_assoc, Units.mul_inv, Matrix.mul_one]
    _ = _ := by rw [hU, hinv, Matrix.one_mul]
  rw [hN]
  rfl

omit [Fintype G] in
theorem round_terms_perm (P : SystematicNativePivot L H) (decode : X ≃ G)
    (rowOrder : Fin j ≃ J) (labelOrder : Fin a ≃ A)
    (generator : A → X) (hgen : ∀ a, decode (generator a) = L.generator a)
    (N : Matrix J J Bit)
    (hN : N.map (algebraMap Bit (MonoidAlgebra Bit G)) = (inverseAugmentationUnit P.pivot).val) :
    ((shiftedTerms rowOrder rowOrder labelOrder generator L.inverse N H
      (P.localChange.val.submatrix id P.second)).map (decodeTerm decode)).Perm
      (translationTerms ((inverseAugmentationUnit P.pivot).val * P.pivot.val)) := by
  rw [P.pivot_eq, ← hN]
  exact decoded_shiftedTerms_perm L decode rowOrder rowOrder labelOrder generator hgen N H _

omit [Fintype G] in
theorem load_terms_perm (P : SystematicNativePivot L H) (decode : X ≃ G)
    (rowOrder : Fin j ≃ J) (inputOrder : Fin i ≃ ↥P.inputLabels) (labelOrder : Fin a ≃ A)
    (generator : A → X) (hgen : ∀ a, decode (generator a) = L.generator a)
    (N : Matrix J J Bit)
    (hN : N.map (algebraMap Bit (MonoidAlgebra Bit G)) = (inverseAugmentationUnit P.pivot).val) :
    ((shiftedTerms rowOrder inputOrder labelOrder generator L.inverse N H
      (P.localChange.val.submatrix id Subtype.val)).map (decodeTerm decode)).Perm
      (translationTerms ((inverseAugmentationUnit P.pivot).val * P.loadBlock)) := by
  rw [SystematicNativePivot.loadBlock, ← hN]
  exact decoded_shiftedTerms_perm L decode rowOrder inputOrder labelOrder generator hgen N H _

end Compare

end QLDPCEncoding.OrderedTranslationTerms
