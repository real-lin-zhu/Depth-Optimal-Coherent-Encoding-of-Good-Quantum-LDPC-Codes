import QLDPCEncoding.DecodedInverse
import QLDPCEncoding.PivotCost

namespace QLDPCEncoding.FastLine
open OrderedTranslationTerms TailProjection AddressBlocks
variable {I X G : Type} [Fintype I] [DecidableEq I] [DecidableEq X] {r : ℕ}
  (rows : Fin r ≃ I) (N : Matrix I I Bit)

def binaryList (one : X) : Terms I X :=
  terms (enumerate rows) (enumerate rows) [()] (fun _ => one) (fun i j _ => N i j)

def invert [Group X] [Fintype X] (one : X) (go : VisitOrder X) (run : Generator I X) (ts : Terms I X) :
    Option (TailImage (I × X)) :=
  (run ts).map fun c => thenRows ((AdditiveFFT.WireOrder.numbered rows).pairs (AdditiveFFT.WireOrder.labels go)).toVisitOrder (sparseRows go (binaryList rows N one)) c

variable [Group X] [Fintype X] [Group G] [Fintype G] [DecidableEq G]
  (e : X ≃* G) (M : (Matrix I I (MonoidAlgebra Bit G))ˣ)
  (hN : N.map (algebraMap Bit (MonoidAlgebra Bit G)) = (inverseAugmentationUnit M).val)

include hN in
theorem binaryList_perm :
    (binaryList rows N (1:X)).Perm
      (translationTerms (descend e.symm.toMonoidHom (inverseAugmentationUnit M)).val) := by
  have hc (i j : I) (x : X) : coefficient [()] (fun _ => (1:X)) (fun i j _ => N i j) i j x =
      ((descend e.symm.toMonoidHom (inverseAugmentationUnit M)).val i j).coeff x := by
    change _ = (MonoidAlgebra.mapDomainAlgHom Bit Bit e.symm.toMonoidHom
      ((inverseAugmentationUnit M).val i j)).coeff x
    rw [AddressBlocks.coeff,← hN]
    change _ = (MonoidAlgebra.single (1:G) (N i j)).coeff (e x)
    simp [coefficient,Finsupp.single_apply,show 1 = e x ↔ 1 = x by rw [← e.map_one,e.injective.eq_iff]]
  have hp := decoded_terms_perm (enumerate rows) (enumerate rows) [()] (fun _ => (1:X))
    (fun i j _ => N i j) (enumerate_nodup rows) (enumerate_nodup rows)
    (mem_enumerate rows) (mem_enumerate rows) (Equiv.refl X) _ hc
  rw [show decodeTerm (I := I) (J := I) (Equiv.refl X) = id from rfl,List.map_id] at hp
  exact hp

include hN in
theorem invert_spec (go : VisitOrder X) (run : Generator I X)
    (cost : Terms I X → Cost) (hc : Correct run cost) (ts : Terms I X)
    (hG : IsPGroup 2 G)
    (ht : (ts.map (decodeTerm e)).Perm (translationTerms (inverseAugmentationUnit M*M).val)) :
    let L := (Equiv.refl I).prodCongr e.toEquiv
    let u := sparseCost (descend e.symm.toMonoidHom (inverseAugmentationUnit M)).val
    ∃ c, invert rows N 1 go run ts = some c ∧
      Issued (relabelRows L c) (regularLine (M⁻¹).val) (u.thenDo (cost ts) (Fintype.card (I × X))) := by
  let p := e.symm.toMonoidHom
  let U := inverseAugmentationUnit M
  have ha := sparseRows_spec go _ _ (binaryList_perm rows N e M hN)
  obtain ⟨c,hr,hi⟩ := runDecoded e run cost hc ts _ hG (FastLine.normalized M) ht
  have hj := ha.thenDo hi ((AdditiveFFT.WireOrder.numbered rows).pairs (AdditiveFFT.WireOrder.labels go)).toVisitOrder
  have he : regularLine ((descend p (U*M))⁻¹).val * regularLine (descend p U).val =
      regularLine ((descend p M)⁻¹).val := by
    have hv : ((descend p (U*M))⁻¹).val * (descend p U).val = ((descend p M)⁻¹).val := by
      unfold descend
      rw [map_mul,← Units.val_mul,mul_inv_rev,inv_mul_cancel_right]
    rw [← hv,regularLine_mul]
    rfl
  unfold p U at he
  rw [he] at hj
  exact ⟨_,by rw [invert,hr]; rfl,hj.renumber _ _ (readLine e (M⁻¹).val)⟩

end QLDPCEncoding.FastLine
