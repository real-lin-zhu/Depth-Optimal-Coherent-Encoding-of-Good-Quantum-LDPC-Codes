import QLDPCEncoding.InverseListing
import QLDPCEncoding.SparseTranslationWork
import QLDPCEncoding.PivotCost

namespace QLDPCEncoding.InverseListing
open OrderedTranslationTerms
noncomputable section
variable {A G I X : Type} [Group G] [Fintype G] [DecidableEq G]
  [Fintype A] [DecidableEq A] [Fintype I] [DecidableEq I] [Nonempty I]
  [DecidableEq X] {n r a : ℕ} {L : PairedLabels A G} {H : Matrix I A Bit}

/-- The column scan starts with the counted translation descriptors derived
from the fixed label data, including cancellation of repeated shifts. -/
theorem nativeColumns (P : SystematicNativePivot L H) (E : Subgroup G)
    (hG : IsPGroup 2 G) (hE : ∀ e : E, e^2 = 1)
    (order : Fin n ≃ I × G) (rows : Fin r ≃ I) (labels : Fin a ≃ A)
    (decode : X ≃ G) (gen : A → X) (hgen : ∀ i, decode (gen i) = L.generator i)
    (N : Matrix I I Bit)
    (hinv : N * ((H.submatrix id L.inverse) * P.localChange.val.submatrix id P.second) = 1)
    (equal : X → X → Counted Bool) (lookupWork K : ℕ)
    (he : ∀ x y, (equal x y).value = decide (x = y))
    (hEq : ∀ x y, (equal x y).work ≤ K) (hLookup : lookupWork ≤ K) (hWeight : 10*r+4 ≤ K) :
    let h := Nat.card (G ⧸ E)
    let U := inverseAugmentationUnit P.pivot*P.pivot
    let t := shiftedTermsWithWork equal lookupWork rows rows labels gen L.inverse N H
      (P.localChange.val.submatrix id P.second)
    let v := columns order rows (t.value.map (decodeTerm decode)) (2^(Nat.log 2 (2*(r*h))+1)-1)
    t.work + v.work ≤ sparseTermWorkFactor a r r * (2*K+10) +
      r*(n*(1+4*r*h*(r*r*a+1))) ∧
    ∀ i j g, read order v.value[rows.symm j] (i,g) = ((U⁻¹).val i j).coeff g := by
  intro h U t v
  have hp : (t.value.map (decodeTerm decode)).Perm (translationTerms U.val) := by
    unfold t
    rw [shiftedTermsWithWork_value _ _ he]
    exact round_terms_perm P decode rows labels gen hgen N (inverseAugmentation_eq_of_local P N hinv)
  have hm := (hp.map TranslationTerm.matrix).sum_eq.trans (sum_translationTerms_matrix _)
  obtain ⟨hv,hout⟩ := inverseCoefficients order rows E hG hE U (FastLine.normalized P.pivot) _ hm
  have ht : t.work ≤ sparseTermWorkFactor a r r * (2*K+10) :=
    shiftedTermsWithWork_work_le equal lookupWork he rows rows labels gen L.inverse N H _ K hEq hLookup hWeight
  have hlen : (t.value.map (decodeTerm decode)).length ≤ r*r*a := by
    rw [hp.length_eq,← show Fintype.card I = r from
      (Fintype.card_congr rows.symm).trans (Fintype.card_fin _),
      ← show Fintype.card A = a from (Fintype.card_congr labels.symm).trans (Fintype.card_fin _)]
    exact FastLine.pivotTerms P
  exact ⟨Nat.add_le_add ht (hv.trans (by gcongr)),hout⟩

end
end QLDPCEncoding.InverseListing
