import QLDPCEncoding.BinaryFormula
import QLDPCEncoding.BinaryKernelElimination

/-!
# Counting the binary work in ordered elimination

The elimination evaluates every row-column pairing with AND and XOR,
scans those bits for the first pivot, and evaluates the column updates.
The counted routine returns the same ordered columns and retained
indices as the kernel construction. The bound counts bit reads,
operations, tests and writes in these binary arrays. The transport of the
integer indices for free coordinates is outside this count.
-/

namespace QLDPCEncoding.BinaryKernelElimination

open BinaryFormula (eval work)

variable {n k : ℕ}

def pairingFormula (n : ℕ) : BinaryFormula (Bool × Fin n) :=
  BinaryFormula.dot ((List.finRange n).map fun i =>
    (.input (false, i), .input (true, i)))

private def evalPairing (row column : Word n) : Bit :=
  eval (fun p => word (if p.1 then column else row) p.2) (pairingFormula n)

private theorem evalPairing_eq (row column : Word n) : evalPairing row column = pairing row column := by
  simp [evalPairing, pairingFormula, pairing, BinaryFormula.eval_dot, List.map_map, Function.comp_def, eval]

theorem work_pairingFormula_le (n : ℕ) : work (pairingFormula n) ≤ 1 + n * 4 := by
  unfold pairingFormula
  have hp : ∀ p ∈ (List.finRange n).map
      (fun i => (BinaryFormula.input (false, i), BinaryFormula.input (true, i))),
      work p.1 + work p.2 ≤ 2 := by
    intro p hp
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hp
    rfl
  simpa only [List.length_map, List.length_finRange] using BinaryFormula.work_dot_le _ 2 hp

private def scanPivot : {k : ℕ} → (Fin k → Bool) → Option (Fin k) × ℕ
  | 0, _ => (none, 0)
  | _ + 1, p =>
    if p 0 then (some 0, 2)
    else
      let rest := scanPivot (p ∘ Fin.succ)
      (rest.1.map Fin.succ, rest.2 + 2)

private theorem scanPivot_eq (p : Fin k → Bool) : (scanPivot p).1 = Fin.find? p := by
  induction k with
  | zero => simp [scanPivot]
  | succ k ih =>
    rw [scanPivot, Fin.find?_succ]
    by_cases h : p 0
    · rw [if_pos h, if_pos h]
    · rw [if_neg h, if_neg h]
      exact congrArg (Option.map Fin.succ) (ih (p ∘ Fin.succ))

private theorem scanPivot_work_le (p : Fin k → Bool) : (scanPivot p).2 ≤ 2 * k := by
  induction k with
  | zero => simp [scanPivot]
  | succ k ih =>
    by_cases h : p 0
    · simp [scanPivot, h]
    · have ht := ih (p ∘ Fin.succ)
      simp only [scanPivot, if_neg h]
      omega

private def updateFormula : BinaryFormula (Fin 3) :=
  .xor (.input 0) (.and (.input 1) (.input 2))

private def updateBit (a weight pivot : Bit) : Bit :=
  eval (fun i => if i = 0 then a else if i = 1 then weight else pivot) updateFormula

private theorem updateBit_eq (a weight pivot : Bit) : updateBit a weight pivot = a - weight * pivot := by
  change a + weight * pivot = a - weight * pivot
  revert a weight pivot
  decide

private def updateColumns (columns : Columns n (k + 1)) (values : Word (k + 1)) (p : Fin (k + 1)) :
    Columns n k :=
  Vector.ofFn fun i =>
    let j := p.succAbove i
    Vector.ofFn fun x => updateBit columns[j.val][x.val] values[j.val] columns[p.val][x.val]

private theorem updateColumns_eq (columns : Columns n (k + 1)) (values : Word (k + 1)) (p : Fin (k + 1)) :
    updateColumns columns values p = erasePivot columns values p := by
  apply Vector.ext
  intro i hi
  apply Vector.ext
  intro j hj
  simp only [updateColumns, erasePivot, Vector.getElem_ofFn, updateBit_eq]

def eliminateWithWork (row : Word n) : {k : ℕ} → Columns n k → RowReduction n k × ℕ
  | 0, table => (⟨0, table, Function.Embedding.refl _⟩, 0)
  | k + 1, table =>
    let values := table.map (evalPairing row)
    let pivot := scanPivot (fun j : Fin (k + 1) => decide (values[j.val] ≠ 0))
    let readWork := (k + 1) * (work (pairingFormula n) + 1) + pivot.2
    match pivot.1 with
    | none => (⟨k + 1, table, Function.Embedding.refl _⟩, readWork)
    | some p =>
      (⟨k, updateColumns table values p, ⟨p.succAbove, p.succAbove_right_injective⟩⟩,
        readWork + k * n * (work updateFormula + 1))

theorem eliminateWithWork_eq (row : Word n) (table : Columns n k) :
    (eliminateWithWork row table).1 = eliminate row table := by
  cases k with
  | zero => rfl
  | succ k =>
    let values := table.map (pairing row)
    have hvalues : table.map (evalPairing row) = values := by
      apply congrArg (fun f => table.map f)
      exact funext (evalPairing_eq row)
    simp only [eliminateWithWork, eliminate, hvalues, scanPivot_eq]
    cases Fin.find? (fun i : Fin (k + 1) => decide (values[i.val] ≠ 0)) with
    | none => rfl
    | some p =>
      exact congrArg (fun cols : Columns n k =>
        (⟨k, cols, ⟨p.succAbove, p.succAbove_right_injective⟩⟩ : RowReduction n (k + 1)))
        (updateColumns_eq table values p)

theorem eliminateWithWork_bound (row : Word n) (table : Columns n k) :
    (eliminateWithWork row table).2 ≤ k * (10 * n + 4) := by
  cases k with
  | zero => simp [eliminateWithWork]
  | succ k =>
    let values := table.map (evalPairing row)
    let pivot := scanPivot (fun j : Fin (k + 1) => decide (values[j.val] ≠ 0))
    let readWork := (k + 1) * (work (pairingFormula n) + 1) + pivot.2
    have hread : readWork ≤ (k + 1) * (4 * n + 4) := calc
      _ ≤ (k + 1) * (1 + n * 4 + 1) + 2 * (k + 1) :=
        Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.add_le_add_right (work_pairingFormula_le n) 1))
          (scanPivot_work_le _)
      _ = _ := by ring
    change (match pivot.1 with
      | none => (⟨k + 1, table, Function.Embedding.refl _⟩, readWork)
      | some p => (⟨k, updateColumns table values p, ⟨p.succAbove, p.succAbove_right_injective⟩⟩,
        readWork + k * n * (work updateFormula + 1)) : RowReduction n (k + 1) × ℕ).2 ≤ _
    cases hp : pivot.1 with
    | none =>
      exact hread.trans (Nat.mul_le_mul_left _ (by omega))
    | some p =>
      calc
        _ ≤ (k + 1) * (4 * n + 4) + (k + 1) * n * 6 :=
          Nat.add_le_add hread (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.le_succ k)))
        _ = _ := by ring

private def stepWithWork (state : State n) (row : Word n) : State n × ℕ :=
  let out := eliminateWithWork row state.columns
  (⟨out.1.size, out.1.columns, Vector.ofFn fun i => state.free[(out.1.retained i).val]⟩, out.2)

private theorem stepWithWork_eq (state : State n) (row : Word n) :
    (stepWithWork state row).1 = step state row :=
  congrArg (fun out : RowReduction n state.size => (⟨out.size, out.columns,
    Vector.ofFn fun i => state.free[(out.retained i).val]⟩ : State n))
    (eliminateWithWork_eq row state.columns)

def reduceWithWork : List (Word n) → State n → State n × ℕ
  | [], state => (state, 0)
  | row :: rest, state =>
    let one := stepWithWork state row
    let tail := reduceWithWork rest one.1
    (tail.1, one.2 + tail.2)

theorem reduceWithWork_eq (rows : List (Word n)) (state : State n) :
    (reduceWithWork rows state).1 = reduce rows state := by
  induction rows generalizing state with
  | nil => rfl
  | cons row rows ih =>
    rw [reduceWithWork, reduce, List.foldl_cons]
    rw [stepWithWork_eq]
    exact ih _

theorem reduceWithWork_bound (rows : List (Word n)) (state : State n) (hsize : state.size ≤ n) :
    (reduceWithWork rows state).2 ≤ rows.length * (n * (10 * n + 4)) := by
  induction rows generalizing state with
  | nil => simp [reduceWithWork]
  | cons row rows ih =>
    have hcurrent : (stepWithWork state row).2 ≤ n * (10 * n + 4) :=
      (eliminateWithWork_bound row state.columns).trans (Nat.mul_le_mul_right _ hsize)
    have hnext : (stepWithWork state row).1.size ≤ n := by
      rw [stepWithWork_eq]
      exact (step_size_le state row).trans hsize
    rw [reduceWithWork]
    calc
      _ ≤ n * (10 * n + 4) + rows.length * (n * (10 * n + 4)) :=
        Nat.add_le_add hcurrent (ih _ hnext)
      _ = _ := by simp [Nat.add_mul, Nat.succ_mul, Nat.add_comm]

theorem kernelColumns_binary_work (rows : List (Word n)) :
    let output := reduceWithWork rows (initial n)
    output.1 = kernelColumns rows ∧ output.2 ≤ rows.length * (n * (10 * n + 4)) :=
  ⟨reduceWithWork_eq rows (initial n), reduceWithWork_bound rows (initial n) le_rfl⟩

end QLDPCEncoding.BinaryKernelElimination
