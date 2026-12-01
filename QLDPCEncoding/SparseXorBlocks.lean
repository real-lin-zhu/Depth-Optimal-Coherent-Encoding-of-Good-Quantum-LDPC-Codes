import QLDPCEncoding.SparseXorCircuit
import QLDPCEncoding.CSSReducedWeight
import Mathlib.Data.Matrix.ColumnRowPartitioned

/-!
# Sparse block matrices for carrying wires through a core call
-/

namespace QLDPCEncoding

open QEC.Coding Matrix
open scoped Classical

noncomputable section

variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K]

private theorem weight_identity_row (i : I) : HammingWeight ((1 : Matrix I I Bit).row i) = 1 := by
  have h : hammingSupport ((1 : Matrix I I Bit).row i) = {i} := by
    ext j
    simp [hammingSupport, Matrix.row, Matrix.one_apply, eq_comm]
  rw [HammingWeight, h, Finset.card_singleton]

private theorem weight_identity_column (i : I) : HammingWeight ((1 : Matrix I I Bit).col i) = 1 := by
  have h : (1 : Matrix I I Bit).col i = (1 : Matrix I I Bit).row i := by
    funext j
    simp [Matrix.col, Matrix.row, Matrix.one_apply, eq_comm]
  rw [h, weight_identity_row]

theorem MatrixWeightBound.one : MatrixWeightBound (1 : Matrix I I Bit) 1 :=
  ⟨fun i => (weight_identity_row i).le, fun i => (weight_identity_column i).le⟩

theorem MatrixWeightBound.zero : MatrixWeightBound (0 : Matrix J I Bit) 0 := by
  constructor
  · intro _
    change HammingWeight (0 : Bits I) ≤ 0
    rw [HammingWeight_zero]
  · intro _
    change HammingWeight (0 : Bits J) ≤ 0
    rw [HammingWeight_zero]

omit [Fintype I] in
private theorem weight_fromRows_column (A : Matrix J I Bit) (B : Matrix K I Bit) (i : I) :
    HammingWeight ((Matrix.fromRows A B).col i) = HammingWeight (A.col i) + HammingWeight (B.col i) := by
  have h : (Matrix.fromRows A B).col i = Sum.elim (A.col i) (B.col i) := by
    funext j
    cases j <;> rfl
  rw [h, hammingWeight_sum_elim]

omit [Fintype I] in
private theorem weight_fromCols_row (A : Matrix I J Bit) (B : Matrix I K Bit) (i : I) :
    HammingWeight ((Matrix.fromCols A B).row i) = HammingWeight (A.row i) + HammingWeight (B.row i) := by
  have h : (Matrix.fromCols A B).row i = Sum.elim (A.row i) (B.row i) := by
    funext j
    cases j <;> rfl
  rw [h, hammingWeight_sum_elim]

theorem MatrixWeightBound.fromRows {A : Matrix J I Bit} {B : Matrix K I Bit} {a b : ℕ}
    (hA : MatrixWeightBound A a) (hB : MatrixWeightBound B b) :
    MatrixWeightBound (Matrix.fromRows A B) (a + b) := by
  constructor
  · rintro (j | k)
    · exact (hA.1 j).trans (Nat.le_add_right _ _)
    · exact (hB.1 k).trans (Nat.le_add_left _ _)
  · intro i
    rw [weight_fromRows_column]
    exact Nat.add_le_add (hA.2 i) (hB.2 i)

theorem MatrixWeightBound.fromCols {A : Matrix I J Bit} {B : Matrix I K Bit} {a b : ℕ}
    (hA : MatrixWeightBound A a) (hB : MatrixWeightBound B b) :
    MatrixWeightBound (Matrix.fromCols A B) (a + b) := by
  constructor
  · intro i
    rw [weight_fromCols_row]
    exact Nat.add_le_add (hA.1 i) (hB.1 i)
  · rintro (j | k)
    · exact (hA.2 j).trans (Nat.le_add_right _ _)
    · exact (hB.2 k).trans (Nat.le_add_left _ _)

namespace SparseXorCircuit

theorem card_entries_one : Fintype.card (Entry (1 : Matrix I I Bit)) = Fintype.card I := by
  rw [card_entries_eq_rowSum]
  simp only [rowSupport_card, weight_identity_row, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Nat.cast_id, mul_one]

theorem card_entries_zero : Fintype.card (Entry (0 : Matrix J I Bit)) = 0 := by
  have h (j : J) : Fintype.card (RowSupport (0 : Matrix J I Bit) j) = 0 := by
    rw [rowSupport_card]
    change HammingWeight (0 : Bits I) = 0
    rw [HammingWeight_zero]
  simp only [card_entries_eq_rowSum, h, Finset.sum_const_zero]

theorem card_entries_fromRows (A : Matrix J I Bit) (B : Matrix K I Bit) :
    Fintype.card (Entry (Matrix.fromRows A B)) = Fintype.card (Entry A) + Fintype.card (Entry B) := by
  simp only [card_entries_eq_rowSum, Fintype.sum_sum_type, rowSupport_card]
  rfl

theorem card_entries_fromCols (A : Matrix I J Bit) (B : Matrix I K Bit) :
    Fintype.card (Entry (Matrix.fromCols A B)) = Fintype.card (Entry A) + Fintype.card (Entry B) := by
  simp only [card_entries_eq_columnSum, Fintype.sum_sum_type, columnSupport_card]
  rfl

end SparseXorCircuit

end

end QLDPCEncoding
