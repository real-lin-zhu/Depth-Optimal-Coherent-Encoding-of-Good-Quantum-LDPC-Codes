import QLDPCEncoding.CutRank
import QLDPCEncoding.MatchedPivots

/-!
# Row and column weights of the two smaller cores
-/

namespace QLDPCEncoding

open QEC.Coding
open scoped Matrix

variable {I J K : Type*} [Fintype I] [Fintype J] [Fintype K]

def MatrixWeightBound (M : Matrix J I Bit) (η : ℕ) : Prop :=
  (∀ j, HammingWeight (M.row j) ≤ η) ∧ (∀ i, HammingWeight (M.col i) ≤ η)

private theorem hammingWeight_comp_embedding_le {S T : Type*} [Fintype S] [Fintype T]
    (w : Bits T) (e : S ↪ T) : HammingWeight (w ∘ e) ≤ HammingWeight w := by
  rw [HammingWeight, HammingWeight, ← Finset.card_map e]
  apply Finset.card_le_card
  intro x hx
  obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp hx
  simpa [hammingSupport] using hi

theorem MatrixWeightBound.submatrix {S T : Type*} [Fintype S] [Fintype T]
    {M : Matrix J I Bit} {η : ℕ} (h : MatrixWeightBound M η) (rows : S ↪ J) (cols : T ↪ I) :
    MatrixWeightBound (M.submatrix rows cols) η := by
  exact ⟨fun j => (hammingWeight_comp_embedding_le (M.row (rows j)) cols).trans (h.1 (rows j)),
    fun i => (hammingWeight_comp_embedding_le (M.col (cols i)) rows).trans (h.2 (cols i))⟩

theorem MatrixWeightBound.add {M N : Matrix J I Bit} {a b : ℕ}
    (hM : MatrixWeightBound M a) (hN : MatrixWeightBound N b) : MatrixWeightBound (M + N) (a + b) :=
  ⟨fun j => (HammingWeight_add_le (M.row j) (N.row j)).trans (add_le_add (hM.1 j) (hN.1 j)),
    fun i => (HammingWeight_add_le (M.col i) (N.col i)).trans (add_le_add (hM.2 i) (hN.2 i))⟩

omit [Fintype I] in
private theorem matrix_mul_columnWeight_le {M : Matrix K J Bit} {N : Matrix J I Bit} {a b : ℕ}
    (hM : ∀ j, HammingWeight (M.col j) ≤ a) (hN : ∀ i, HammingWeight (N.col i) ≤ b) (i : I) :
    HammingWeight ((M * N).col i) ≤ a * b := by
  classical
  have hcol (j : J) : M.mulVecLin (Pi.single j 1) = M.col j := by
    funext k
    simp [Matrix.mulVec, dotProduct, Matrix.col, Pi.single_apply]
  have h := weight_apply_le_column_bound M.mulVecLin a (fun j => (hcol j).symm ▸ hM j) (N.col i)
  exact h.trans (Nat.mul_le_mul_left a (hN i))

theorem MatrixWeightBound.mul {M : Matrix K J Bit} {N : Matrix J I Bit} {a b : ℕ}
    (hM : MatrixWeightBound M a) (hN : MatrixWeightBound N b) : MatrixWeightBound (M * N) (a * b) := by
  refine ⟨fun k => ?_, matrix_mul_columnWeight_le hM.2 hN.2⟩
  have h := matrix_mul_columnWeight_le (M := Nᵀ) (N := Mᵀ) hN.1 hM.1 k
  rw [← Matrix.transpose_mul, Nat.mul_comm b a] at h
  exact h

/-- The selected rows and columns retain the original weight bound, and
their smaller core has the predicted quadratic bound. -/
theorem sparse_core_weight_bound {M : Matrix I I Bit} {η : ℕ} (hM : MatrixWeightBound M η)
    (rows cols : J ↪ I) :
    let U := M.submatrix id cols
    let V := M.submatrix rows id
    let B := M.submatrix rows cols
    MatrixWeightBound U η ∧ MatrixWeightBound V η ∧ MatrixWeightBound (B + V * U) (η + η ^ 2) := by
  have hU : MatrixWeightBound (M.submatrix id cols) η := hM.submatrix (Equiv.refl I).toEmbedding cols
  have hV : MatrixWeightBound (M.submatrix rows id) η := hM.submatrix rows (Equiv.refl I).toEmbedding
  refine ⟨hU, hV, ?_⟩
  rw [pow_two]
  exact (hM.submatrix rows cols).add (hV.mul hU)

private theorem hammingWeight_comp_embedding_add_one_le {S T : Type*} [Fintype S] [Fintype T]
    [DecidableEq T] (w : Bits T) (e : S ↪ T) (t : T) (ht : w t ≠ 0) (he : ∀ s, e s ≠ t) :
    HammingWeight (w ∘ e) + 1 ≤ HammingWeight w := by
  let kept := (hammingSupport (w ∘ e)).map e
  have ht' : t ∉ kept := by
    intro hmem
    obtain ⟨s, _, hs⟩ := Finset.mem_map.mp hmem
    exact he s hs
  have hsub : insert t kept ⊆ hammingSupport w := by
    intro u hu
    rcases Finset.mem_insert.mp hu with rfl | hu
    · simpa [hammingSupport] using ht
    · obtain ⟨s, hs, rfl⟩ := Finset.mem_map.mp hu
      simpa [hammingSupport] using hs
  have h := Finset.card_le_card hsub
  rw [Finset.card_insert_of_notMem ht'] at h
  simpa only [kept, Finset.card_map, HammingWeight] using h

private theorem offDiagonal_weight_bound {S T : Type*} [Fintype S] [Fintype T] [DecidableEq I]
    {M : Matrix I I Bit} {η : ℕ} (hM : MatrixWeightBound M η) (hdiag : ∀ i, M i i ≠ 0)
    (rows : S ↪ I) (cols : T ↪ I) (hsep : ∀ s t, rows s ≠ cols t) :
    MatrixWeightBound (M.submatrix rows cols) (η - 1) := by
  constructor
  · intro s
    have h := (hammingWeight_comp_embedding_add_one_le (M.row (rows s)) cols (rows s) (hdiag _) (fun t => (hsep s t).symm)).trans
      (hM.1 (rows s))
    exact Nat.le_sub_of_add_le h
  · intro t
    have h := (hammingWeight_comp_embedding_add_one_le (M.col (cols t)) rows (cols t) (hdiag _) (fun s => hsep s t)).trans
      (hM.2 (cols t))
    exact Nat.le_sub_of_add_le h

/-- When the matched entries lie on the diagonal, the off-diagonal
interfaces use one fewer entry per row and column. -/
theorem schur_core_weight_bound [DecidableEq I] {M : Matrix I I Bit} {η : ℕ}
    (hM : MatrixWeightBound M η) (hdiag : ∀ i, M i i ≠ 0) (chosen : Finset I) :
    let rest := {i : I // i ∉ chosen}
    let F := M.submatrix (Subtype.val : chosen → I) (Subtype.val : rest → I)
    let G := M.submatrix (Subtype.val : rest → I) (Subtype.val : chosen → I)
    let D := M.submatrix (Subtype.val : rest → I) (Subtype.val : rest → I)
    MatrixWeightBound F (η - 1) ∧ MatrixWeightBound G (η - 1) ∧ MatrixWeightBound (D + G * F) (η + (η - 1) ^ 2) := by
  let s := Function.Embedding.subtype (fun i : I => i ∈ chosen)
  let T := {i : I // i ∉ chosen}
  let t := Function.Embedding.subtype (fun i : I => i ∉ chosen)
  have hst (i : chosen) (j : T) : s i ≠ t j := by
    intro he
    have h : (i : I) = ↑j := he
    exact j.property (h ▸ i.property)
  have hF : MatrixWeightBound (M.submatrix (Subtype.val : chosen → I) (Subtype.val : T → I)) (η - 1) :=
    offDiagonal_weight_bound hM hdiag s t hst
  have hG : MatrixWeightBound (M.submatrix (Subtype.val : T → I) (Subtype.val : chosen → I)) (η - 1) :=
    offDiagonal_weight_bound hM hdiag t s (fun j i => (hst i j).symm)
  have hD : MatrixWeightBound (M.submatrix (Subtype.val : T → I) (Subtype.val : T → I)) η := hM.submatrix t t
  refine ⟨hF, hG, ?_⟩
  rw [pow_two]
  exact hD.add (hG.mul hF)

end QLDPCEncoding
