import QLDPCEncoding.RoutingSpace

namespace QLDPCEncoding.SparseReadout
open AdditiveFFT FastLine TailProjection
variable {I J B P : Type} [Fintype I] [Fintype J] [Fintype B] [Nonempty B] [Fintype P]
    (lines : Fin (Fintype.card B) ≃ B) (left : Fin (Fintype.card I) ≃ I)
    (right : Fin (Fintype.card J) ≃ J) (e : B × (I ⊕ J) ≃ P)
    (xs : EdgeList I J) (a : TailImage J)

theorem placed_width {ls} (hl : placeLines lines left right e xs a = some ls)
    (n r : ℕ) (hf : a.1.order.Fits (spaceFactor (Nat.log 2 n)))
    (hr : Fintype.card P ≤ r) :
    (tags left right a.1.order).tag.bound ≤ 2^routingWidth n r := by
  apply tags_width left right a.1.order n r hf
  unfold placeLines at hl
  split at hl
  · rename_i fit
    have hb : 0 < Fintype.card B := Fintype.card_pos
    have hN : Fintype.card P =
        Fintype.card B*(Fintype.card I+Fintype.card J) := by
      rw [← Fintype.card_congr e,Fintype.card_prod,Fintype.card_sum]
    have hs : (tags left right a.1.order).size ≤ Fintype.card P := by
      rw [hN,(tag_cost _ _ _).1]
      have he : (Fintype.card B-1)*(Fintype.card I+Fintype.card J)+
          (Fintype.card I+Fintype.card J) = Fintype.card B*(Fintype.card I+Fintype.card J) := by
        rw [← Nat.succ_mul,Nat.succ_eq_add_one,Nat.sub_add_cancel hb]
      unfold AdditiveFFT.Bank.carrier at fit
      omega
    exact hs.trans hr
  · contradiction

end QLDPCEncoding.SparseReadout

namespace QLDPCEncoding.PivotPattern
open SparseReadout AdditiveFFT FastLine TailProjection
variable {A I G : Type} [Fintype A] [DecidableEq A] [Fintype I] [DecidableEq I]
    [Group G] [Fintype G] [DecidableEq G] {H : Matrix I A Bit} {flip : A → A}
    (D : PivotPattern flip H) (s : D.Split)
    (rows : Fin (Fintype.card I) ≃ I) (labels : Fin (Fintype.card A) ≃ A)
    {n : ℕ} (go : Fin n ≃ G) (gen : A → G) (c : TailImage (I × G))

def lineBound :=
  let l := cardOrder (finProdFinEquiv.symm.trans (s.order.prodCongr go))
  let r := cardOrder (finProdFinEquiv.symm.trans (rows.prodCongr go))
  (tags l r c.1.order).tag.bound

variable [Nonempty A]

theorem shear_width (right : Bool) {ls} (hl : D.shear s rows labels go gen c right = some ls)
    (r : ℕ) (hf : c.1.order.Fits (spaceFactor (Nat.log 2 n)))
    (hr : Fintype.card (Face A A G) ≤ r) :
    D.lineBound s rows go c ≤ 2^routingWidth n r := by
  let e := (Equiv.refl A).prodCongr (D.wires s G)
  let f := (Equiv.refl I).prodCongr (Equiv.inv G)
  let l := cardOrder (finProdFinEquiv.symm.trans (s.order.prodCongr go))
  let r := cardOrder (finProdFinEquiv.symm.trans (rows.prodCongr go))
  cases right <;> simp only [shear,lineBound,Bool.false_eq_true,↓reduceIte] at hl ⊢
  · exact placed_width labels l r (e.trans (exchange A G)) (D.loadRows s rows labels go gen false) c hl n _ hf hr
  · exact placed_width labels l r e (D.loadRows s rows labels go gen true) (relabelRows f c) hl n _ hf hr

end QLDPCEncoding.PivotPattern
