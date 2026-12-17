import QLDPCEncoding.NativeOrderedTerms
import QLDPCEncoding.BlockReduction

namespace QLDPCEncoding.AddressBlocks
open OrderedTranslationTerms DegreeCorrection
variable {I G H : Type} [DecidableEq I] [DecidableEq H] {r : ℕ}

def weight (j i : I) (t : TranslationTerm I I G) : Bit :=
  if j = t.destination ∧ i = t.source then 1 else 0

/-- Project the shifts and cancel collisions in the quotient, using only
the supplied translation list and the local row order. -/
def down (rows : Fin r ≃ I) (p : G → H) (ts : List (TranslationTerm I I G)) :=
  terms (enumerate rows) (enumerate rows) ts (fun t => p t.shift) weight

noncomputable section
variable [Group G] [Group H] [Fintype I] [DecidableEq G] (p : G →* H)

def descend (U : (Matrix I I (MonoidAlgebra Bit G))ˣ) :=
  Units.map (MonoidAlgebra.mapDomainAlgHom Bit Bit p).toRingHom.mapMatrix.toMonoidHom U

theorem normalized (U : (Matrix I I (MonoidAlgebra Bit G))ˣ)
    (hu : reduce I G U.val = 1) : reduce I H (descend p U).val = 1 := by
  rw [← hu]
  ext i j
  change augmentation (MonoidAlgebra.mapDomainAlgHom Bit Bit p (U.val i j)) =
    augmentation (U.val i j)
  induction U.val i j using MonoidAlgebra.induction_on with
  | of a =>
    have ha : MonoidAlgebra.mapDomainAlgHom Bit Bit p (MonoidAlgebra.of Bit G a) =
        MonoidAlgebra.of Bit H (p a) := MonoidAlgebra.mapDomain_single
    rw [ha,augmentation_of,augmentation_of]
  | add x y hx hy => simp only [map_add,hx,hy]
  | smul c x hx => simp only [map_smul,hx]

theorem projected (ts : List (TranslationTerm I I G)) (j i : I) (g : H) :
    coefficient ts (fun t => p t.shift) weight j i g =
      (MonoidAlgebra.mapDomainAlgHom Bit Bit p ((ts.map TranslationTerm.matrix).sum j i)).coeff g := by
  induction ts with
  | nil => simp [coefficient]
  | cons t ts ih =>
    simp only [coefficient,List.map_cons,List.sum_cons] at ih ⊢
    rw [Matrix.add_apply,map_add,MonoidAlgebra.coeff_add,Finsupp.add_apply,ih]
    congr 1
    by_cases ht : j = t.destination ∧ i = t.source
    · have he : MonoidAlgebra.mapDomainAlgHom Bit Bit p (MonoidAlgebra.single t.shift 1) =
          MonoidAlgebra.single (p t.shift) 1 := MonoidAlgebra.mapDomain_single
      simp only [TranslationTerm.matrix,Matrix.of_apply,weight,if_pos ht,he]
      simp [Finsupp.single_apply]
    · simp [weight,ht,TranslationTerm.matrix]

theorem down_perm (rows : Fin r ≃ I) (ts : List (TranslationTerm I I G))
    (M : (Matrix I I (MonoidAlgebra Bit G))ˣ) (ht : ts.Perm (translationTerms M.val)) :
    (down rows p ts).Perm (translationTerms (descend p M).val) := by
  have he := (ht.map TranslationTerm.matrix).sum_eq.trans (sum_translationTerms_matrix _)
  have hv := decoded_terms_perm (enumerate rows) (enumerate rows) ts (fun t => p t.shift)
    weight (enumerate_nodup rows) (enumerate_nodup rows) (mem_enumerate rows)
    (mem_enumerate rows) (Equiv.refl H) (descend p M).val (by
      intro j i g
      rw [projected,he]
      rfl)
  have hi : decodeTerm (I := I) (J := I) (Equiv.refl H) = id := rfl
  rw [hi,List.map_id] at hv
  exact hv

end
end QLDPCEncoding.AddressBlocks
