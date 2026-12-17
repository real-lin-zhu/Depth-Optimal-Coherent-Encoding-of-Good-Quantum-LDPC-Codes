import QLDPCEncoding.PivotProgram

namespace QLDPCEncoding
open OrderedTranslationTerms

/-- The two sets of pivot labels, the local column change and the
binary normalization matrix are fixed before choosing the group. -/
structure PivotPattern {A I : Type} [Fintype A] [DecidableEq A] [Fintype I] [DecidableEq I]
    (flip : A → A) (H : Matrix I A Bit) where
  first : I ↪ A
  second : I ↪ A
  disjoint : ∀ j, second j ∉ Set.range first
  localChange : (Matrix A A Bit)ˣ
  first_eq : ∀ j a, (H * localChange.val) j a = if first j = a then 1 else 0
  fixes : ∀ a ∉ Set.range first, ∀ b, localChange.val a b = (1 : Matrix A A Bit) a b
  normal : (Matrix I I Bit)ˣ
  normal_eq : normal.val = H.submatrix id flip * localChange.val.submatrix id second

namespace PivotPattern
variable {A I G : Type} [Fintype A] [DecidableEq A] [Fintype I] [DecidableEq I]
  [Group G] [Fintype G] [DecidableEq G] {H : Matrix I A Bit} {flip : A → A}

noncomputable def ofPivot {L : PairedLabels A G} (P : SystematicNativePivot L H) :
    PivotPattern L.inverse H where
  first := P.first
  second := P.second
  disjoint := P.disjoint
  localChange := P.localChange
  first_eq := P.first_eq
  fixes := P.fixes_complement
  normal := Units.map (augmentation (E := G)).toRingHom.mapMatrix.toMonoidHom P.pivot
  normal_eq := by
    change P.pivot.val.map (augmentation (E := G)) = _
    rw [P.pivot_eq,normalized_augmentation]

variable (D : PivotPattern flip H) (L : PairedLabels A G)
  (hf : L.inverse = flip) (hG : IsPGroup 2 G)

include hf hG in
theorem isUnit : IsUnit (normalizedShiftedBlock L H (D.localChange.val.submatrix id D.second)) := by
  apply (isUnit_iff_isUnit_augmentation hG _).mpr
  rw [normalized_augmentation,hf,← D.normal_eq]
  exact D.normal.isUnit

noncomputable def atGroup : SystematicNativePivot L H where
  first := D.first
  second := D.second
  disjoint := D.disjoint
  localChange := D.localChange
  first_eq := D.first_eq
  fixes_complement := D.fixes
  pivot := (D.isUnit L hf hG).unit
  pivot_eq := (D.isUnit L hf hG).unit_spec

def shifts {X : Type} [DecidableEq X] {r a : ℕ} (rows : Fin r ≃ I)
    (labels : Fin a ≃ A) (gen : A → X) :=
  shiftedTerms rows rows labels gen flip (D.normal⁻¹).val H
    (D.localChange.val.submatrix id D.second)

include hf hG in
theorem normal_spec :
    (D.normal⁻¹).val.map (algebraMap Bit (MonoidAlgebra Bit G)) =
      (inverseAugmentationUnit (D.atGroup L hf hG).pivot).val := by
  apply inverseAugmentation_eq_of_local
  rw [hf]
  change (D.normal⁻¹).val * (H.submatrix id flip * D.localChange.val.submatrix id D.second) = 1
  rw [← D.normal_eq,Units.inv_mul]

theorem shifts_spec {X : Type} [DecidableEq X] {r a : ℕ} (rows : Fin r ≃ I)
    (labels : Fin a ≃ A) (gen : A → X) (e : X ≃ G) (he : ∀ i, e (gen i) = L.generator i) :
    let M := (D.atGroup L hf hG).pivot
    ((D.shifts rows labels gen).map (decodeTerm e)).Perm
      (translationTerms (inverseAugmentationUnit M * M).val) := by
  have h := round_terms_perm (D.atGroup L hf hG) e rows labels gen he _ (D.normal_spec L hf hG)
  subst flip
  exact h

end PivotPattern
end QLDPCEncoding
