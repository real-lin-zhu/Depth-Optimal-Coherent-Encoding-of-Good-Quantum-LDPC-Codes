import QLDPCEncoding.CayleyEdgeCoordinates
import QLDPCEncoding.Counted

namespace QLDPCEncoding.CayleyEdgeCoordinates

/- Appendix F.4. Once the action matrices and quotient multiplication
table have been built, one translation uses only table lookups and
binary arithmetic. Each multiply-add charges three reads, AND and XOR.
The outer scan charges the accumulator initialization and output write. -/
variable {d : ℕ}

def multiplyAdd (M : Matrix (Fin d) (Fin d) Bit) (x y : Bits (Fin d)) :
    Counted (Vector Bit d) :=
  let dot := fun i => Counted.scan (List.finRange d)
    fun j => (⟨M i j * y j,5⟩ : Counted Bit)
  let rows := Vector.ofFn fun i =>
    (⟨x i + (dot i).value.sum, (dot i).work + 2⟩ : Counted Bit)
  ⟨rows.map Counted.value,(rows.toList.map Counted.work).sum⟩

theorem multiplyAdd_work (M : Matrix (Fin d) (Fin d) Bit) (x y : Bits (Fin d)) :
    (multiplyAdd M x y).work = d*(d*5+2) := by
  simp [multiplyAdd,Vector.toList_ofFn,List.map_ofFn,Function.comp_def,Counted.scan_work,
    List.map_const',List.sum_replicate_nat,List.ofFn_const]

theorem multiplyAdd_value (M : Matrix (Fin d) (Fin d) Bit) (x y : Bits (Fin d)) :
    (fun i : Fin d => (multiplyAdd M x y).value[i]) = x + M.mulVec y := by
  funext i
  simp [multiplyAdd, Counted.scan_value, Matrix.mulVec, dotProduct]
  congr 1

variable {A C H : Type} [Group H] [DecidableEq H] [Fintype H] [Fintype A] [DecidableEq A]
  {n m : ℕ} (edges : Fin n ≃ A × H) (checks : Fin m ≃ Bool × C × H)
  (s : A → H) (P : Matrix C A Bit)

local notation "G" => CayleyEdgeExtension s (Matrix.toLin' P)
local notation "coord" => extensionEquiv edges checks s P
local notation "M" => shiftMatrix edges checks s P

theorem productLookup (g h : G) :
    let a := coord g
    let b := coord h
    let v := multiplyAdd (M a.2) a.1 b.1
    v.work + 1 = (table edges checks s P).size*((table edges checks s P).size*5+2)+1 ∧
      ((fun i : Fin (table edges checks s P).size => v.value[i]),a.2*b.2) = coord (g*h) := by
  intro a b v
  constructor
  · unfold v; rw [multiplyAdd_work]
  · unfold v
    rw [multiplyAdd_value,extensionEquiv_mul]
    rfl

theorem inverseLookup (g : G) :
    let a := coord g
    let v := multiplyAdd (M a.2⁻¹) 0 a.1
    v.work + 1 = (table edges checks s P).size*((table edges checks s P).size*5+2)+1 ∧
      ((fun i : Fin (table edges checks s P).size => v.value[i]),a.2⁻¹) = coord g⁻¹ := by
  intro a v
  constructor
  · unfold v; rw [multiplyAdd_work]
  · unfold v
    rw [multiplyAdd_value,zero_add,extensionEquiv_inv]
    rfl

end QLDPCEncoding.CayleyEdgeCoordinates
