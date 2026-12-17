import QLDPCEncoding.ProjectedTerms
import QLDPCEncoding.RecursiveCall

namespace QLDPCEncoding.AddressBlocks
open FastLine OrderedTranslationTerms
noncomputable section

variable {I G X : Type} [Group G] [Group X] [Fintype I] [DecidableEq I]
  (e : X ≃* G)

theorem coeff (x : MonoidAlgebra Bit G) (a : X) :
    (MonoidAlgebra.mapDomainAlgHom Bit Bit e.symm.toMonoidHom x).coeff a = x.coeff (e a) :=
  Finsupp.mapDomain_equiv_apply (f := e.symm.toEquiv) x.coeff a

theorem perm [DecidableEq G] [DecidableEq X] (M : (Matrix I I (MonoidAlgebra Bit G))ˣ) :
    ((translationTerms (descend e.symm.toMonoidHom M).val).map (decodeTerm e)).Perm
      (translationTerms M.val) := by
  let f : I × I × X ≃ I × I × G :=
    (Equiv.refl _).prodCongr ((Equiv.refl _).prodCongr e.toEquiv)
  let D := (descend e.symm.toMonoidHom M).val
  have hp : ((translationSupport D).toList.map f).Perm (translationSupport M.val).toList := by
    rw [List.perm_ext_iff_of_nodup ((translationSupport D).nodup_toList.map f.injective)
      (translationSupport M.val).nodup_toList]
    rintro ⟨i,j,g⟩
    obtain ⟨x,rfl⟩ := e.surjective g
    change f (i,j,x) ∈ _ ↔ _
    rw [List.mem_map_of_injective f.injective,Finset.mem_toList,Finset.mem_toList,
      mem_translationSupport,mem_translationSupport]
    change (MonoidAlgebra.mapDomainAlgHom Bit Bit e.symm.toMonoidHom (M.val i j)).coeff x ≠ 0 ↔ _
    rw [coeff]
  let term (p : I × I × G) : TranslationTerm I I G := ⟨p.2.1,p.1,p.2.2⟩
  have h := hp.map term
  rw [List.map_map] at h
  rw [translationTerms,List.map_map]
  exact h

variable [Fintype X] [Fintype G]

theorem readLine (M : Matrix I I (MonoidAlgebra Bit G)) (x : Line I G) (p : I × X) :
    let f := (Equiv.refl I).prodCongr e.toEquiv
    regularLine M x (f p) =
      regularLine (M.map (MonoidAlgebra.mapDomainAlgHom Bit Bit e.symm.toMonoidHom)) (x ∘ f) p := by
  classical
  intro f
  have hs : x = ∑ q, x (f q) • Pi.single (f q) (1:Bit) := by
    funext z
    obtain ⟨a,rfl⟩ := f.surjective z
    simp [Finset.sum_apply,Pi.single_apply]
  have ht : x ∘ f = ∑ q, x (f q) • Pi.single q (1:Bit) := by
    funext z
    simp [Finset.sum_apply,Pi.single_apply]
  rw [ht]
  nth_rw 1 [hs]
  rw [map_sum,map_sum,Finset.sum_apply,Finset.sum_apply]
  apply Finset.sum_congr rfl
  rintro ⟨j,v⟩ _
  obtain ⟨i,u⟩ := p
  simp only [map_smul,Pi.smul_apply,entry,Matrix.map_apply,coeff,map_mul,map_inv]
  rfl

variable [DecidableEq G] [DecidableEq X]

theorem runDecoded (run : Generator I X) (cost : Terms I X → Cost) (hc : Correct run cost)
    (ts : Terms I X) (M : (Matrix I I (MonoidAlgebra Bit G))ˣ)
    (hG : IsPGroup 2 G) (hu : DegreeCorrection.reduce I G M.val = 1)
    (ht : (ts.map (decodeTerm e)).Perm (translationTerms M.val)) :
    ∃ c, run ts = some c ∧
      Issued c (regularLine ((descend e.symm.toMonoidHom M)⁻¹).val) (cost ts) := by
  have hp := (ht.trans (perm e M).symm).map (decodeTerm e.symm)
  have he : (decodeTerm (I := I) (J := I) e.symm) ∘ (decodeTerm e) = id := by
    funext t
    simp [decodeTerm]
  rw [List.map_map,List.map_map,he,List.map_id,List.map_id] at hp
  obtain ⟨c,hr,hi⟩ := hc ts _ (hG.of_surjective e.symm.toMonoidHom e.symm.surjective)
    (normalized e.symm.toMonoidHom M hu) hp
  exact ⟨c,hr,hi⟩

end
end QLDPCEncoding.AddressBlocks
