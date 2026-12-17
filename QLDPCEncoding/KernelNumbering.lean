import QLDPCEncoding.NumericBranches

namespace QLDPCEncoding.AdditiveFFT

variable {I G J : Type} {m : ℕ} (order : Fin m ≃ I)

def maskEnum : Fin (2^m) ≃ Finset I where
  toFun i := order.finsetCongr (RowMap.slot (Equiv.refl _) (le_refl _) i)
  invFun s := (WireTag.masks order).encode s
  left_inv i := Fin.ext (maskNumber_slot order i)
  right_inv s := (WireTag.masks order).encode.injective (Fin.ext (maskNumber_slot order _))

theorem Ordinals.unique {n : ℕ} {o p : VisitOrder I} {f : I → ℕ} (hf : Function.Injective f)
    (ho : Ordinals o n f) (hp : Ordinals p n f) : o = p := by
  have he := (List.map_inj_right (f := f) (fun _ _ => @hf _ _)).mp (Eq.trans ho (Eq.symm hp))
  cases o
  cases p
  cases he
  rfl

def numericOrder {n : ℕ} (e : Fin n ≃ I) := (WireOrder.numbered e).toVisitOrder

theorem product_order {n : ℕ} [DecidableEq G] (jo : Fin n ≃ J) (ko : Fin m ≃ G) :
    ((WireOrder.numbered jo).pairs (WireOrder.labels (numericOrder ko))).toVisitOrder =
      numericOrder (finProdFinEquiv.symm.trans (jo.prodCongr ko)) := by
  let e := finProdFinEquiv.symm.trans (jo.prodCongr ko)
  apply Ordinals.unique (Fin.val_injective.comp e.symm.injective) _ (Ordinals.numbered e)
  exact Ordinals.pairs (x := WireOrder.numbered jo) (y := WireOrder.labels (numericOrder ko))
    (Ordinals.numbered jo) (Ordinals.numbered ko)

end QLDPCEncoding.AdditiveFFT

namespace QLDPCEncoding.TailProjection
open AdditiveFFT
variable {I K A : Type} [DecidableEq I] [DecidableEq K] [Fintype A]
    {m : ℕ} (jo : Fin (Fintype.card A) ≃ A) (order : Fin m ≃ I) (e : Finset I ≃ K)

def kernelEnum := finProdFinEquiv.symm.trans (jo.prodCongr ((maskEnum order).trans e))

theorem kernelOrder_eq : kernelOrder order e = numericOrder ((maskEnum order).trans e) := by
  let t := (maskEnum order).trans e
  apply Ordinals.unique (Fin.val_injective.comp t.symm.injective) _ (Ordinals.numbered t)
  exact (Ordinals.masks order).transport e rfl

theorem kernelLabels_eq : kernelLabels jo order e = numericOrder (kernelEnum jo order e) := by
  unfold kernelLabels
  rw [kernelOrder_eq]
  exact product_order jo _

end QLDPCEncoding.TailProjection
