import QLDPCEncoding.FieldArithmetic
import QLDPCEncoding.FieldCircuit

namespace QLDPCEncoding.AdditiveFFT.BinaryField

variable {s : ℕ}

/-- For column i materialize i successive matrix-vector products, each
using s² binary products and additions. Source reads and output writes
are counted per bit. The defining word is a supplied lookup table. -/
def column (u : Word s) (v : Bits (Fin s)) (i : Fin s) : Counted (Vector Bit s) :=
  ⟨Vector.ofFn (powers u v i.val), i.val*(s*(4*s+1))+s⟩

def columns (u : Word s) (v : Bits (Fin s)) :=
  Counted.scan (List.finRange s) (column u v)

theorem columns_work (u : Word s) (v : Bits (Fin s)) :
    (columns u v).work ≤ s*(s*(s*(4*s+1))+s) := by
  unfold columns
  apply (Counted.scan_work_le _ _ (s*(s*(4*s+1))+s) ?_).trans_eq (by rw [List.length_finRange])
  intro i _
  exact Nat.add_le_add_right (Nat.mul_le_mul_right _ i.isLt.le) _

def multiplier (u : Word s) (v : Bits (Fin s)) : Matrix (Fin s) (Fin s) Bit :=
  let table := Vector.ofFn fun i : Fin s => (column u v i).value
  fun j i => table[i.val][j.val]

theorem columns_value (u : Word s) (v : Bits (Fin s)) :
    (columns u v).value = (List.finRange s).map fun i =>
      Vector.ofFn (fun j => multiplier u v j i) := by
  simp [columns,multiplier]

theorem multiplier_run (u : Word s) (v w : Bits (Fin s)) :
    (multiplier u v).mulVec w = multiply u v w := by
  funext j
  simp [Matrix.mulVec,dotProduct,multiplier,column,multiply,mul_comm]

theorem butterfly_matrix (hs : 0 < s) (v : Bits (Fin s)) :
    let _ : Fact (Irreducible (candidate (modulus s))) := ⟨modulus_irreducible hs⟩
    multiplier (modulus s) v =
      matrix (powerCoordinates s) ((powerCoordinates s).symm v) := by
  intro h
  ext i j
  have he := multiply_eq v (Pi.single j 1)
  apply_fun powerCoordinates s at he
  rw [LinearEquiv.apply_symm_apply,← multiplier_run] at he
  have ht := matrixRun (powerCoordinates s) ((powerCoordinates s).symm v)
    ((powerCoordinates s).symm (Pi.single j 1))
  rw [LinearEquiv.apply_symm_apply] at ht
  simpa using congrFun (he.trans ht.symm) i

end QLDPCEncoding.AdditiveFFT.BinaryField
