import QLDPCEncoding.BinaryKernelElimination
import QLDPCEncoding.Counted

namespace QLDPCEncoding.BinaryKernelElimination

variable {n k : ℕ}

/-- Work in scalar operations and vector accesses. Each dot-product term
reads two bits, forms their product and accumulates it. -/
def evaluateRow (row : Word n) (columns : Columns n k) : Counted (Vector Bit k) :=
  let cells := columns.map fun column => Counted.scan (List.finRange n) fun i =>
    (⟨word row i * word column i,4⟩ : Counted Bit)
  ⟨cells.map fun c => c.value.sum,(cells.toList.map Counted.work).sum⟩

theorem evaluateRow_value (row : Word n) (columns : Columns n k) :
    (evaluateRow row columns).value = columns.map (pairing row) := by
  simp [evaluateRow,Vector.map_map,Function.comp_def,Counted.scan_value,pairing]

theorem evaluateRow_work (row : Word n) (columns : Columns n k) :
    (evaluateRow row columns).work = k*(n*4) := by
  simp [evaluateRow,Vector.toList_map,Function.comp_def,Counted.scan_work,List.map_const']

/-- Each eliminated entry reads two column bits and one pivot coefficient,
then performs a multiplication, subtraction and write. A failed pivot
search charges all columns but no row operations. -/
def eliminateCounted (row : Word n) : {k : ℕ} → Columns n k → Counted (RowReduction n k)
  | 0, table => ⟨⟨0,table,Function.Embedding.refl _⟩,0⟩
  | k+1, table =>
    let v := evaluateRow row table
    match Fin.find? (fun p : Fin (k+1) => decide (v.value[p.val] ≠ 0)) with
    | none => ⟨⟨k+1,table,Function.Embedding.refl _⟩,v.work+(k+1)⟩
    | some p => ⟨⟨k,erasePivot table v.value p,⟨p.succAbove,p.succAbove_right_injective⟩⟩,
        v.work+(p.val+1)+k*(n*6+1)⟩

theorem eliminateCounted_value (row : Word n) (columns : Columns n k) :
    (eliminateCounted row columns).value = eliminate row columns := by
  cases k with
  | zero => rfl
  | succ k =>
    rw [eliminateCounted,eliminate]
    simp only [evaluateRow_value]
    split <;> split <;> grind

theorem eliminateCounted_work (row : Word n) (columns : Columns n k) :
    (eliminateCounted row columns).work ≤ k*(n*4)+k+k*(n*6+1) := by
  cases k with
  | zero => simp [eliminateCounted]
  | succ k =>
    rw [eliminateCounted]
    split
    · simp [evaluateRow_work]
    · rename_i p _
      simp only [evaluateRow_work]
      exact Nat.add_le_add (Nat.add_le_add_left p.isLt _) (Nat.mul_le_mul_right _ (Nat.le_succ _))

def countedStep (st : State n) (row : Word n) : Counted (State n) :=
  let a := eliminateCounted row st.columns
  ⟨⟨a.value.size,a.value.columns,Vector.ofFn fun i => st.free[(a.value.retained i).val]⟩,
    a.work + 2*a.value.size⟩

def countedReduce : List (Word n) → State n → Counted (State n)
  | [],st => pure st
  | row :: rows,st => do
    let next ← countedStep st row
    countedReduce rows next

theorem countedStep_value (st : State n) (row : Word n) :
    (countedStep st row).value = step st row := by
  exact congrArg (fun a : RowReduction n st.size =>
    (⟨a.size,a.columns,Vector.ofFn fun i => st.free[(a.retained i).val]⟩ : State n))
    (eliminateCounted_value row st.columns)

theorem countedReduce_value (rows : List (Word n)) (st : State n) :
    (countedReduce rows st).value = reduce rows st := by
  induction rows generalizing st with
  | nil => rfl
  | cons row rows ih =>
    rw [countedReduce,Counted.bind_value,countedStep_value,ih]
    rfl

def rowBudget (n : ℕ) := n*(n*4)+n+n*(n*6+1)+2*n

theorem countedReduce_work (rows : List (Word n)) (st : State n) (h : st.size ≤ n) :
    (countedReduce rows st).work ≤ rows.length*rowBudget n := by
  induction rows generalizing st with
  | nil => simp [countedReduce]
  | cons row rows ih =>
    have hn := (step_size_le st row).trans h
    have hb : (countedStep st row).work ≤ rowBudget n := by
      have he : (eliminateCounted row st.columns).value.size ≤ n := by
        rw [eliminateCounted_value]; exact hn
      apply (Nat.add_le_add (eliminateCounted_work row st.columns) (Nat.mul_le_mul_left 2 he)).trans
      unfold rowBudget
      gcongr
    rw [countedReduce,Counted.bind_work,countedStep_value,List.length_cons,Nat.succ_mul,Nat.add_comm]
    exact Nat.add_le_add (ih _ hn) hb

def kernelScan (rows : List (Word n)) : Counted (State n) :=
  let z := countedReduce rows (initial n)
  ⟨z.value,n*n+n+z.work⟩

theorem kernelScan_spec (rows : List (Word n)) :
    (kernelScan rows).value = kernelColumns rows ∧
    (kernelScan rows).work ≤ n*n+n+rows.length*rowBudget n :=
  ⟨countedReduce_value _ _,Nat.add_le_add_left (countedReduce_work _ _ le_rfl) _⟩

end QLDPCEncoding.BinaryKernelElimination
