import QLDPCEncoding.EliminationWork
import QLDPCEncoding.CayleyEdgeCoordinates

namespace QLDPCEncoding.CayleyEdgeCoordinates
open BinaryKernelElimination

variable {A C H : Type} [Group H] [DecidableEq H] {n m h : ℕ}
    (edges : Fin n ≃ A × H) (checks : Fin m ≃ Bool × C × H)
    (s : A → H) (P : Matrix C A Bit)

/-- Ordered parity rows use the supplied quotient product and inverse
tables. Allow eight operations per entry for addressing, testing the
corner and reading or writing the local coefficient. -/
def basisScan : Counted (State n) := do
  let a ← Counted.scan (List.finRange m) fun i =>
    (⟨row edges s P (checks i),8*n+1⟩ : Counted (Word n))
  kernelScan a

theorem basisScan_spec :
    (basisScan edges checks s P).value = table edges checks s P ∧
    (basisScan edges checks s P).work ≤ m*(8*n+1)+(n*n+n+m*rowBudget n) := by
  obtain ⟨hv,hw⟩ := kernelScan_spec (rows edges checks s P)
  have he : (rows edges checks s P).length = m := by simp [rows]
  rw [he] at hw
  unfold basisScan
  rw [Counted.bind_value,Counted.bind_work,Counted.scan_value]
  refine ⟨hv,Nat.add_le_add ?_ hw⟩
  simp [Counted.scan_work,List.map_const']

/-- Materialize the action of each quotient element once. Each entry
reads a free coordinate, translates the corresponding edge, and reads
the required bit of the basis column. -/
def precompute (order : Fin h ≃ H) (T : State n) :
    Counted (Vector (Columns T.size T.size) h) :=
  let matrices := Vector.ofFn fun k : Fin h =>
    Vector.ofFn fun i : Fin T.size => Vector.ofFn fun j : Fin T.size =>
      let e := edges T.free[j.val]
      word T.columns[i.val] (edges.symm (e.1,order k * e.2))
  ⟨matrices,h*(T.size*(8*T.size+1)+1)⟩

theorem precompute_value (order : Fin h ≃ H) (k : Fin h)
    (i j : Fin (table edges checks s P).size) :
    (precompute edges order (table edges checks s P)).value[k][i][j] =
      shiftMatrix edges checks s P (order k) i j := by
  simp [precompute,shiftMatrix,word]

theorem preparation_work (order : Fin h ≃ H) :
    let z := basisScan edges checks s P
    z.work + (precompute edges order z.value).work ≤
      m*(8*n+1)+(n*n+n+m*rowBudget n) + h*(n*(8*n+1)+1) := by
  intro z
  obtain ⟨he,hw⟩ := basisScan_spec edges checks s P
  apply Nat.add_le_add hw
  have hl : z.value.size ≤ n := by
    unfold z
    rw [he]
    exact kernelColumns_size_le _
  dsimp only [precompute]
  gcongr

/-- The actual precomputed array, indexed by the proven dimension of
the edge code. Transport changes only the size proof. -/
def actionTable (order : Fin h ≃ H) :
    Vector (Columns (table edges checks s P).size (table edges checks s P).size) h :=
  (basisScan_spec edges checks s P).1 ▸
    (precompute edges order (basisScan edges checks s P).value).value

theorem actionTable_value (order : Fin h ≃ H) (k : Fin h)
    (i j : Fin (table edges checks s P).size) :
    (actionTable edges checks s P order)[k][i][j] =
      shiftMatrix edges checks s P (order k) i j := by
  have ht (T : State n) (he : T = table edges checks s P) :
      (he ▸ (precompute edges order T).value :
        Vector (Columns (table edges checks s P).size (table edges checks s P).size) h) =
      (precompute edges order (table edges checks s P)).value := by
    subst T
    rfl
  unfold actionTable
  rw [ht]
  exact precompute_value _ _ _ _ _ _ _ _

end QLDPCEncoding.CayleyEdgeCoordinates
