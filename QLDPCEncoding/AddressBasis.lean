import QLDPCEncoding.AddressOps
import QLDPCEncoding.EliminationWork
import QLDPCEncoding.CayleyEdgeCoordinates

namespace QLDPCEncoding.AddressOps
open BinaryKernelElimination
namespace Edge

variable {A C X H : Type} [DecidableEq X] {n m : ℕ}
    (o : AddressOps X) (edges : Fin n ≃ A × X) (checks : Fin m ≃ Bool × C × X)
    (v : A → X) (P : Matrix C A Bit)

def entry (r : Bool × C × X) (a : A × X) : Bit :=
  if a.2 = (if r.1 then o.mul r.2.2 (o.inv (v a.1)) else r.2.2)
    then P r.2.1 a.1 else 0

def rows : List (Word n) :=
  (List.finRange m).map fun i =>
    Vector.ofFn fun j => entry o v P (checks i) (edges j)

def basis : State n := (kernelScan (rows o edges checks v P)).value

def action (T : State n) (x : X) : Matrix (Fin T.size) (Fin T.size) Bit :=
  fun i j =>
    let a := edges T.free[j.val]
    word T.columns[i.val] (edges.symm (a.1,o.mul x a.2))

def label (T : State n) (a : A) : Bits (Fin T.size) :=
  fun i => word T.columns[i.val] (edges.symm (a,o.unit))

variable [Group H] [DecidableEq H] (e : X ≃ H) (s : A → H)

def edgeOrder := edges.trans ((Equiv.refl A).prodCongr e)

def checkOrder :=
  checks.trans ((Equiv.refl Bool).prodCongr ((Equiv.refl C).prodCongr e))

theorem rows_spec (ho : o.Models e) (hv : ∀ a, e (v a) = s a) :
    rows o edges checks v P =
      CayleyEdgeCoordinates.rows (edgeOrder edges e) (checkOrder checks e) s P := by
  unfold rows CayleyEdgeCoordinates.rows
  apply List.map_congr_left
  intro i _
  unfold CayleyEdgeCoordinates.row
  congr 1
  funext j
  simp only [entry,edgeOrder,checkOrder,CayleyEdgeCoordinates.entry,
    Equiv.trans_apply,Equiv.prodCongr_apply,Equiv.refl_apply]
  by_cases h : (checks i).1 = true <;> simp [h,← hv,← ho.inv,← ho.mul,e.injective.eq_iff]

theorem basis_spec (ho : o.Models e) (hv : ∀ a, e (v a) = s a) :
    basis o edges checks v P =
      CayleyEdgeCoordinates.table (edgeOrder edges e) (checkOrder checks e) s P := by
  rw [basis,(kernelScan_spec _).1,rows_spec o edges checks v P e s ho hv]
  rfl

theorem action_spec (ho : o.Models e) (T : State n) (x : X) (i j : Fin T.size) :
    action o edges T x i j =
      let a := edgeOrder edges e T.free[j.val]
      word T.columns[i.val] ((edgeOrder edges e).symm (a.1,e x*a.2)) := by
  simp [action,edgeOrder,← ho.mul]

theorem label_spec (ho : o.Models e) (T : State n) (a : A) (i : Fin T.size) :
    label o edges T a i = word T.columns[i.val] ((edgeOrder edges e).symm (a,1)) := by
  simp [label,edgeOrder,← ho.unit]

end Edge
end QLDPCEncoding.AddressOps
