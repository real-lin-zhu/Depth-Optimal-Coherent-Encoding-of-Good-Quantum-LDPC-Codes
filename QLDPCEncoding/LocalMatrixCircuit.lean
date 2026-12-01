import QLDPCEncoding.CircuitReference
import Mathlib.LinearAlgebra.Matrix.Transvection

/-!
# Bounded CNOT synthesis of local binary matrices

At a pivot, row and column additions clear a row and column using at most
twice the remaining dimension plus one transvections. Over the binary
field each nonidentity transvection is one CNOT. Repeating this on the
smaller block gives a circuit with at most the square of the label count.
-/

namespace QLDPCEncoding

open scoped Matrix
open Matrix Matrix.Pivot Matrix.TransvectionStruct Sum

noncomputable section

section Reduction

private theorem clear_last_pivot {r : ℕ} (M : Matrix (Fin r ⊕ Unit) (Fin r ⊕ Unit) Bit)
    (h : M (inr ()) (inr ()) ≠ 0) :
    ∃ L R : List (TransvectionStruct (Fin r ⊕ Unit) Bit), L.length = r ∧ R.length = r ∧
      IsTwoBlockDiagonal ((L.map toMatrix).prod * M * (R.map toMatrix).prod) := by
  let L : List (TransvectionStruct (Fin r ⊕ Unit) Bit) := List.ofFn fun i : Fin r =>
    ⟨inl i, inr (), by simp, -M (inl i) (inr ()) / M (inr ()) (inr ())⟩
  let R : List (TransvectionStruct (Fin r ⊕ Unit) Bit) := List.ofFn fun i : Fin r =>
    ⟨inr (), inl i, by simp, -M (inr ()) (inl i) / M (inr ()) (inr ())⟩
  refine ⟨L, R, by simp [L], by simp [R], ?_⟩
  have hL : L.map toMatrix = listTransvecCol M := by simp [L, listTransvecCol, Function.comp_def]
  have hR : R.map toMatrix = listTransvecRow M := by simp [R, listTransvecRow, Function.comp_def]
  rw [hL, hR]
  exact isTwoBlockDiagonal_listTransvecCol_mul_mul_listTransvecRow M h

private theorem bounded_block_reduction {r : ℕ} (M : Matrix (Fin r ⊕ Unit) (Fin r ⊕ Unit) Bit) :
    ∃ L R : List (TransvectionStruct (Fin r ⊕ Unit) Bit), L.length + R.length ≤ 2 * r + 1 ∧
      IsTwoBlockDiagonal ((L.map toMatrix).prod * M * (R.map toMatrix).prod) := by
  classical
  by_cases hd : IsTwoBlockDiagonal M
  · exact ⟨[], [], by simp, by simpa using hd⟩
  by_cases hp : M (inr ()) (inr ()) = 0
  · have hOff : ∃ i : Fin r, M (inl i) (inr ()) ≠ 0 ∨ M (inr ()) (inl i) ≠ 0 := by
      by_contra! h
      apply hd
      constructor
      · ext i a
        cases a
        exact (h i).1
      · ext a i
        cases a
        exact (h i).2
    obtain ⟨i, hi | hi⟩ := hOff
    · let t : TransvectionStruct (Fin r ⊕ Unit) Bit := ⟨inr (), inl i, by simp, 1⟩
      have h : (t.toMatrix * M) (inr ()) (inr ()) ≠ 0 := by
        simpa [t, hp] using hi
      obtain ⟨L, R, hL, hR, he⟩ := clear_last_pivot (t.toMatrix * M) h
      refine ⟨L ++ [t], R, by simp only [List.length_append, List.length_singleton, hL, hR]; omega, ?_⟩
      simpa only [List.map_append, List.map_cons, List.map_nil, List.prod_append, List.prod_cons,
        List.prod_nil, Matrix.mul_one, Matrix.mul_assoc] using he
    · let t : TransvectionStruct (Fin r ⊕ Unit) Bit := ⟨inl i, inr (), by simp, 1⟩
      have h : (M * t.toMatrix) (inr ()) (inr ()) ≠ 0 := by
        simpa [t, hp] using hi
      obtain ⟨L, R, hL, hR, he⟩ := clear_last_pivot (M * t.toMatrix) h
      refine ⟨L, t :: R, by simp only [List.length_cons, hL, hR]; omega, ?_⟩
      simpa only [List.map_cons, List.prod_cons, Matrix.mul_assoc] using he
  · obtain ⟨L, R, hL, hR, he⟩ := clear_last_pivot M hp
    exact ⟨L, R, by omega, he⟩

private theorem bounded_diagonal_reduction {A : Type} [Fintype A] [DecidableEq A] (M : Matrix A A Bit) :
    ∃ (L R : List (TransvectionStruct A Bit)) (d : A → Bit),
      L.length + R.length ≤ Fintype.card A * Fintype.card A ∧
        (L.map toMatrix).prod * M * (R.map toMatrix).prod = diagonal d := by
  suffices ∀ n, Fintype.card A = n → ∃ (L R : List (TransvectionStruct A Bit)) (d : A → Bit),
      L.length + R.length ≤ n * n ∧
        (L.map toMatrix).prod * M * (R.map toMatrix).prod = diagonal d by exact this _ rfl
  intro n hn
  induction n generalizing A M with
  | zero =>
    refine ⟨[], [], fun _ => 1, by simp, ?_⟩
    have h := Fintype.card_eq_zero_iff.mp hn
    ext i j
    exact h.elim i
  | succ r ih =>
    let e : A ≃ Fin r ⊕ Unit := Fintype.equivOfCardEq (by rw [hn]; simp)
    let N := reindexAlgEquiv Bit _ e M
    obtain ⟨L₁, R₁, hsize, hblock⟩ := bounded_block_reduction N
    let S := (L₁.map toMatrix).prod * N * (R₁.map toMatrix).prod
    let T := toBlocks₁₁ S
    obtain ⟨L₀, R₀, d, hsize₀, hred⟩ := ih T (by simp)
    let L := L₀.map (sumInl Unit) ++ L₁
    let R := R₁ ++ R₀.map (sumInl Unit)
    let d' : Fin r ⊕ Unit → Bit := Sum.elim d (fun _ => S (inr ()) (inr ()))
    have hS : S = fromBlocks T 0 0 (diagonal fun _ => S (inr ()) (inr ())) := by
      have hb : toBlocks₂₂ S = diagonal (fun _ => S (inr ()) (inr ())) := by
        ext a b
        cases a
        cases b
        rfl
      calc
        S = fromBlocks T (toBlocks₁₂ S) (toBlocks₂₁ S) (toBlocks₂₂ S) := (fromBlocks_toBlocks S).symm
        _ = _ := by rw [hblock.1, hblock.2, hb]
    have hdiag : (L.map toMatrix).prod * N * (R.map toMatrix).prod = diagonal d' := by
      have he : (L₀.map (toMatrix ∘ sumInl Unit)).prod * S * (R₀.map (toMatrix ∘ sumInl Unit)).prod =
          diagonal d' := by
        rw [show d' = Sum.elim d (fun _ => S (inr ()) (inr ())) from rfl]
        conv_lhs => rw [hS]
        simp [hred]
      simpa only [L, R, List.map_append, List.map_map, List.prod_append, S, Matrix.mul_assoc] using he
    refine ⟨L.map (reindexEquiv e.symm), R.map (reindexEquiv e.symm), d' ∘ e, ?_, ?_⟩
    · simp only [L, R, List.length_map, List.length_append]
      rw [show (r + 1) * (r + 1) = r * r + (2 * r + 1) by ring]
      omega
    · have hback : M = reindexAlgEquiv Bit _ e.symm N := by simp [N]
      rw [hback]
      simp_rw [List.map_map, toMatrix_reindexEquiv_prod, ← map_mul, hdiag]
      simp

end Reduction

section Gates

variable {A : Type} [Fintype A] [DecidableEq A]

private def transvectionGates (t : TransvectionStruct A Bit) : List (CNOT A) :=
  if t.c = 0 then [] else [⟨t.j, t.i, t.hij.symm⟩]

private theorem run_transvectionGates (t : TransvectionStruct A Bit) (x : Bits A) :
    CNOT.run (transvectionGates t) x = t.toMatrix.mulVec x := by
  by_cases h : t.c = 0
  · simp [transvectionGates, h, CNOT.run, TransvectionStruct.toMatrix]
  · have hb : ∀ c : Bit, c = 0 ∨ c = 1 := by decide
    have h1 := (hb t.c).resolve_left h
    simp only [transvectionGates, h, if_false, CNOT.run, List.foldl_cons, List.foldl_nil]
    funext i
    simp [TransvectionStruct.toMatrix, Matrix.transvection, Matrix.add_mulVec, Matrix.single_mulVec_eq,
      CNOT.apply, h1, Pi.single_apply, eq_comm]

private theorem run_transvectionList (L : List (TransvectionStruct A Bit)) (x : Bits A) :
    CNOT.run (L.flatMap transvectionGates) x = (L.reverse.map toMatrix).prod.mulVec x := by
  induction L generalizing x with
  | nil => simp [CNOT.run]
  | cons t L ih =>
    rw [List.flatMap_cons, CNOT.run_append, ih, run_transvectionGates, Matrix.mulVec_mulVec,
      List.reverse_cons, List.map_append, List.prod_append]
    simp

private theorem transvectionList_length (L : List (TransvectionStruct A Bit)) :
    (L.flatMap transvectionGates).length ≤ L.length := by
  induction L with
  | nil => simp
  | cons t L ih =>
    rw [List.flatMap_cons, List.length_append, List.length_cons]
    have h : (transvectionGates t).length ≤ 1 := by unfold transvectionGates; split <;> simp
    omega

private theorem inverseTransvectionMatrix (t : TransvectionStruct A Bit) :
    t.inv.toMatrix = t.toMatrix := by
  have h : ∀ c : Bit, -c = c := by decide
  simp [TransvectionStruct.inv, TransvectionStruct.toMatrix, h]

/-- Synthesize the exact local label map using at most one CNOT per square
entry of the label matrix. -/
theorem exists_localMatrixCircuit (M : Matrix A A Bit) (hM : IsUnit M) :
    ∃ gates : List (CNOT A), gates.length ≤ Fintype.card A * Fintype.card A ∧
      ∀ x : Bits A, CNOT.run gates x = M.mulVec x := by
  obtain ⟨L, R, d, hn, hd⟩ := bounded_diagonal_reduction M
  have hdet : (diagonal d).det = M.det := by
    rw [← hd, det_mul, det_mul, det_toMatrix_prod, det_toMatrix_prod, one_mul, mul_one]
  have hprod : (∏ i, d i) ≠ 0 := by
    rw [← det_diagonal, hdet]
    exact ((M.isUnit_iff_isUnit_det).mp hM).ne_zero
  have hbit : ∀ c : Bit, c = 0 ∨ c = 1 := by decide
  have hd1 : d = 1 := by
    funext i
    exact (hbit (d i)).resolve_left (Finset.prod_ne_zero_iff.mp hprod i (Finset.mem_univ i))
  rw [hd1, diagonal_one'] at hd
  have hl : (L.reverse.map toMatrix).prod * (L.map toMatrix).prod = 1 := by
    simpa only [Function.comp_def, inverseTransvectionMatrix] using reverse_inv_prod_mul_prod L
  have hr : (R.map toMatrix).prod * (R.reverse.map toMatrix).prod = 1 := by
    simpa only [Function.comp_def, inverseTransvectionMatrix] using prod_mul_reverse_inv_prod R
  have he : M = (L.reverse.map toMatrix).prod * (R.reverse.map toMatrix).prod := by
    have hstep : M * (R.map toMatrix).prod = (L.reverse.map toMatrix).prod := by
      calc
        _ = (L.reverse.map toMatrix).prod * ((L.map toMatrix).prod * M * (R.map toMatrix).prod) := by
          rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hl, Matrix.one_mul]
        _ = _ := by rw [hd, Matrix.mul_one]
    calc
      M = M * ((R.map toMatrix).prod * (R.reverse.map toMatrix).prod) := by rw [hr, Matrix.mul_one]
      _ = _ := by rw [← Matrix.mul_assoc, hstep]
  refine ⟨R.flatMap transvectionGates ++ L.flatMap transvectionGates, ?_, ?_⟩
  · rw [List.length_append]
    have hL := transvectionList_length L
    have hR := transvectionList_length R
    omega
  · intro x
    rw [CNOT.run_append, run_transvectionList, run_transvectionList, Matrix.mulVec_mulVec, ← he]

end Gates

end

end QLDPCEncoding
