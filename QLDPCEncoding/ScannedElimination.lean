import QLDPCEncoding.TableAccess

namespace QLDPCEncoding.BinaryKernelElimination

variable {n k : ℕ}

def pivotReduction (row : Word n) : {k : ℕ} → Columns n k → k ≤ n → RowReduction n k
  | 0, cols, _ => ⟨0,cols,Function.Embedding.refl _⟩
  | k+1, cols, h =>
    let v := cols.map (dotScan row)
    match pivotScan v h with
    | none => ⟨k+1,cols,Function.Embedding.refl _⟩
    | some p => ⟨k,erasedScan cols v p h,⟨p.succAbove,p.succAbove_right_injective⟩⟩

theorem pivotReduction_eq (row : Word n) (cols : Columns n k) (h : k ≤ n) :
    pivotReduction row cols h = eliminate row cols := by
  cases k with
  | zero => rfl
  | succ k =>
    rw [pivotReduction,eliminate]
    have he : dotScan row = pairing row := funext (dotScan_eq row)
    simp only [he,pivotScan_eq,erasedScan_eq]
    split <;> split <;> grind

def pivotStep (s : State n) (h : s.size ≤ n) (row : Word n) : State n :=
  let a := pivotReduction row s.columns h
  ⟨a.size,a.columns,Vector.ofFn fun i => (access n n s.free (a.retained i) h).value⟩

theorem pivotStep_eq (s : State n) (h : s.size ≤ n) (row : Word n) :
    pivotStep s h row = step s row := by
  simp only [pivotStep,(access_spec n s.free _ h (by omega)).1]
  exact congrArg (fun a : RowReduction n s.size =>
    (⟨a.size,a.columns,Vector.ofFn fun i => s.free[(a.retained i).val]⟩ : State n))
    (pivotReduction_eq row s.columns h)

/-- For each possible pivot and column, allow two full bit reads per dot
product term, a pivot test, three source lookups, the row update and
one retained-coordinate lookup. The loop bounds use the original size. -/
def scanRowBudget (n : ℕ) :=
  let r := accessBudget n
  n*(n*(2*r+4) + (r+2) + (3*r+n*(2*r+6)+1) + (r+n+2))

def scanReduce : List (Word n) → (s : State n) → s.size ≤ n → Counted (State n)
  | [],s,_ => pure s
  | r::rs,s,h =>
    let z := pivotStep s h r
    have hz : z.size ≤ n := by
      rw [show z = step s r from pivotStep_eq s h r]
      exact (step_size_le _ _).trans h
    let t := scanReduce rs z hz
    ⟨t.value,scanRowBudget n+t.work⟩

theorem scanReduce_spec (l : List (Word n)) (s : State n) (h : s.size ≤ n) :
    (scanReduce l s h).value = reduce l s ∧
    (scanReduce l s h).work = l.length*scanRowBudget n := by
  induction l generalizing s with
  | nil => simp [scanReduce,reduce]
  | cons r rs ih =>
    have hz : (pivotStep s h r).size ≤ n := by
      rw [pivotStep_eq]
      exact (step_size_le _ _).trans h
    obtain ⟨he,hw⟩ := ih (pivotStep s h r) hz
    simp only [scanReduce,he,hw,List.length_cons,Nat.succ_mul rs.length]
    rw [pivotStep_eq]
    exact ⟨rfl,add_comm _ _⟩

def scanKernel (l : List (Word n)) : Counted (State n) :=
  let t := scanReduce l (initial n) le_rfl
  ⟨t.value,n*n+n*(n+1)+t.work⟩

theorem scanKernel_spec (l : List (Word n)) :
    (scanKernel l).value = kernelColumns l ∧
    (scanKernel l).work = n*n+n*(n+1)+l.length*scanRowBudget n := by
  exact ⟨(scanReduce_spec l (initial n) le_rfl).1,
    congrArg (_ + ·) (scanReduce_spec l (initial n) le_rfl).2⟩

end QLDPCEncoding.BinaryKernelElimination
