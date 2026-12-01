import QLDPCEncoding.BinaryFormula
import QLDPCEncoding.Counted

/-!
# Evaluating binary formulas with sequential input reads

An input read starts at the front of a list of bits and scans to its
specified position. The cost includes returning to the front. This
replaces unit-cost input reads by the visits needed to scan the memory.
-/

namespace QLDPCEncoding.BinaryFormula

variable {I : Type*}

private def readCell : ℕ → List Bit → Bit × ℕ
  | _, [] => (0, 0)
  | 0, b :: _ => (b, 1)
  | i + 1, _ :: bs =>
    let rest := readCell i bs
    (rest.1, rest.2 + 2)

private theorem readCell_eq (memory : List Bit) (i : ℕ) :
    (readCell i memory).1 = memory.getD i 0 := by
  induction memory generalizing i with
  | nil => cases i <;> rfl
  | cons b memory ih =>
    cases i with
    | zero => rfl
    | succ i => exact ih i

private theorem readCell_work_le (memory : List Bit) (i : ℕ) :
    (readCell i memory).2 ≤ 2 * memory.length := by
  induction memory generalizing i with
  | nil => simp [readCell]
  | cons b memory ih =>
    cases i with
    | zero => simp [readCell, Nat.mul_succ]
    | succ i =>
      change (readCell i memory).2 + 2 ≤ 2 * (memory.length + 1)
      rw [Nat.mul_succ]
      exact Nat.add_le_add_right (ih i) 2

/-- Evaluate each formula node with the supplied counted input reader. -/
def evalWithReads (read : I → Counted Bit) : BinaryFormula I → Counted Bit
  | .input i => read i
  | .literal b => ⟨b, 1⟩
  | .and left right =>
    let l := evalWithReads read left
    let r := evalWithReads read right
    ⟨l.value * r.value, l.work + r.work + 1⟩
  | .xor left right =>
    let l := evalWithReads read left
    let r := evalWithReads read right
    ⟨l.value + r.value, l.work + r.work + 1⟩

theorem evalWithReads_value (read : I → Counted Bit) (formula : BinaryFormula I) :
    (evalWithReads read formula).value = eval (fun i => (read i).value) formula := by
  induction formula with
  | input i => rfl
  | literal b => rfl
  | and left right hl hr => simp only [evalWithReads, eval, hl, hr]
  | xor left right hl hr => simp only [evalWithReads, eval, hl, hr]

theorem evalWithReads_work_le (read : I → Counted Bit) (c : ℕ) (hc : 1 ≤ c)
    (hread : ∀ i, (read i).work ≤ c) (formula : BinaryFormula I) :
    (evalWithReads read formula).work ≤ work formula * c := by
  induction formula with
  | input i => simpa only [evalWithReads, work, one_mul] using hread i
  | literal b => simpa only [evalWithReads, work, one_mul] using hc
  | and left right hl hr =>
    change (evalWithReads read left).work + (evalWithReads read right).work + 1 ≤
      (work left + work right + 1) * c
    rw [Nat.add_mul, Nat.add_mul, one_mul]
    exact Nat.add_le_add (Nat.add_le_add hl hr) hc
  | xor left right hl hr =>
    change (evalWithReads read left).work + (evalWithReads read right).work + 1 ≤
      (work left + work right + 1) * c
    rw [Nat.add_mul, Nat.add_mul, one_mul]
    exact Nat.add_le_add (Nat.add_le_add hl hr) hc

private def countedCell (memory : List Bit) (i : ℕ) : Counted Bit :=
  let out := readCell i memory
  ⟨out.1, out.2⟩

def evalWithScans (position : I → ℕ) (memory : List Bit) (formula : BinaryFormula I) : Bit × ℕ :=
  let out := evalWithReads (countedCell memory ∘ position) formula
  (out.value, out.work)

theorem evalWithScans_eq (position : I → ℕ) (memory : List Bit) (formula : BinaryFormula I) :
    (evalWithScans position memory formula).1 = eval (fun i => memory.getD (position i) 0) formula := by
  simp only [evalWithScans, evalWithReads_value, Function.comp_apply, countedCell, readCell_eq]

theorem evalWithScans_work_le (position : I → ℕ) (memory : List Bit) (formula : BinaryFormula I) :
    (evalWithScans position memory formula).2 ≤ work formula * (2 * memory.length + 1) :=
  evalWithReads_work_le _ _ (Nat.le_add_left ..)
    (fun i => (readCell_work_le memory (position i)).trans (Nat.le_succ _)) formula

end QLDPCEncoding.BinaryFormula
