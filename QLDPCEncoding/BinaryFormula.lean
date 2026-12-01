import QLDPCEncoding.Algebra
import Mathlib.Algebra.BigOperators.Fin

/-!
# Evaluation and work of binary formulas

The operations are input reads, literal bits, AND and XOR. An evaluation
visits each node once. The work counts these visits, including both inputs
of every gate. The formulas for a dot product and for a finite table scan
keep that count explicit.
-/

namespace QLDPCEncoding

inductive BinaryFormula (I : Type*) where
  | input (index : I)
  | literal (bit : Bit)
  | and (left right : BinaryFormula I)
  | xor (left right : BinaryFormula I)

namespace BinaryFormula

variable {I : Type*}

def eval (inputs : I → Bit) : BinaryFormula I → Bit
  | .input index => inputs index
  | .literal bit => bit
  | .and left right => eval inputs left * eval inputs right
  | .xor left right => eval inputs left + eval inputs right

def work : BinaryFormula I → ℕ
  | .input _ | .literal _ => 1
  | .and left right | .xor left right => work left + work right + 1

def dot : List (BinaryFormula I × BinaryFormula I) → BinaryFormula I
  | [] => .literal 0
  | (left, right) :: rest => .xor (.and left right) (dot rest)

theorem eval_dot (inputs : I → Bit) (terms : List (BinaryFormula I × BinaryFormula I)) :
    eval inputs (dot terms) = (terms.map fun p => eval inputs p.1 * eval inputs p.2).sum := by
  induction terms with
  | nil => rfl
  | cons pair rest ih =>
    rcases pair with ⟨left, right⟩
    simp [dot, eval, ih]

theorem work_dot_le (terms : List (BinaryFormula I × BinaryFormula I)) (bound : ℕ)
    (h : ∀ p ∈ terms, work p.1 + work p.2 ≤ bound) :
    work (dot terms) ≤ 1 + terms.length * (bound + 2) := by
  induction terms with
  | nil => simp [dot, work]
  | cons pair rest ih =>
    obtain ⟨left, right⟩ := pair
    have hhead := h (left, right) List.mem_cons_self
    have htail := ih (fun p hp => h p (List.mem_cons_of_mem _ hp))
    simp only [dot, work, List.length_cons, Nat.succ_mul] at *
    omega

def equal : List (BinaryFormula I × BinaryFormula I) → BinaryFormula I
  | [] => .literal 1
  | (left, right) :: rest =>
    .and (.xor (.literal 1) (.xor left right)) (equal rest)

private theorem bit_equality (a b : Bit) : 1 + (a + b) = if a = b then 1 else 0 := by
  revert a b
  decide

theorem eval_equal (inputs : I → Bit) (terms : List (BinaryFormula I × BinaryFormula I)) :
    eval inputs (equal terms) =
      if terms.all (fun p => decide (eval inputs p.1 = eval inputs p.2)) then 1 else 0 := by
  induction terms with
  | nil => rfl
  | cons pair rest ih =>
    obtain ⟨left, right⟩ := pair
    simp only [equal, eval, bit_equality, ih, List.all_cons]
    by_cases h : eval inputs left = eval inputs right
    · have hd : decide (eval inputs left = eval inputs right) = true := decide_eq_true h
      simp only [if_pos h, hd, Bool.true_and, one_mul]
    · have hd : decide (eval inputs left = eval inputs right) = false := by simp [h]
      simp only [if_neg h, hd, Bool.false_and, zero_mul, Bool.false_eq_true, if_false]

theorem work_equal_le (terms : List (BinaryFormula I × BinaryFormula I)) (bound : ℕ)
    (h : ∀ p ∈ terms, work p.1 + work p.2 ≤ bound) :
    work (equal terms) ≤ 1 + terms.length * (bound + 4) := by
  induction terms with
  | nil => simp [equal, work]
  | cons pair rest ih =>
    obtain ⟨left, right⟩ := pair
    have hhead := h (left, right) List.mem_cons_self
    have htail := ih (fun p hp => h p (List.mem_cons_of_mem _ hp))
    simp only [equal, work, List.length_cons, Nat.succ_mul] at *
    omega

variable {n w : ℕ}

def matchKey (query : Fin w → BinaryFormula I) (key : Fin w → Bit) : BinaryFormula I :=
  equal ((List.finRange w).map fun j => (query j, .literal (key j)))

theorem eval_matchKey (inputs : I → Bit) (query : Fin w → BinaryFormula I) (key : Fin w → Bit) :
    eval inputs (matchKey query key) = if (fun j => eval inputs (query j)) = key then 1 else 0 := by
  rw [matchKey, eval_equal]
  have h :
      ((List.finRange w).map fun j => (query j, BinaryFormula.literal (key j))).all
        (fun p => decide (eval inputs p.1 = eval inputs p.2)) ↔
        (fun j => eval inputs (query j)) = key := by
    constructor
    · intro hall
      funext j
      exact of_decide_eq_true (List.all_eq_true.mp hall _ (List.mem_map.mpr
        ⟨j, List.mem_finRange _, rfl⟩))
    · intro he
      apply List.all_eq_true.mpr
      intro p hp
      obtain ⟨j, _, rfl⟩ := List.mem_map.mp hp
      exact decide_eq_true (congrFun he j)
  exact if_congr h rfl rfl

theorem work_matchKey_le (query : Fin w → BinaryFormula I) (key : Fin w → Bit)
    (q : ℕ) (hq : ∀ j, work (query j) ≤ q) :
    work (matchKey query key) ≤ 1 + w * (q + 5) := by
  unfold matchKey
  have ht : ∀ p ∈ (List.finRange w).map (fun j => (query j, BinaryFormula.literal (I := I) (key j))),
      work p.1 + work p.2 ≤ q + 1 := by
    intro p hp
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp hp
    exact Nat.add_le_add_right (hq j) 1
  simpa only [List.length_map, List.length_finRange, Nat.add_assoc] using work_equal_le _ (q + 1) ht

/-- Scan an injectively coded finite table. The sum selects the unique matching key. -/
def lookup (keys : Fin n → Fin w → Bit) (query : Fin w → BinaryFormula I)
    (values : Fin n → BinaryFormula I) : BinaryFormula I :=
  dot ((List.finRange n).map fun i => (matchKey query (keys i), values i))

theorem eval_lookup (inputs : I → Bit) (keys : Fin n → Fin w → Bit)
    (hkeys : Function.Injective keys) (query : Fin w → BinaryFormula I)
    (values : Fin n → BinaryFormula I) (i : Fin n) (hi : ∀ j, eval inputs (query j) = keys i j) :
    eval inputs (lookup keys query values) = eval inputs (values i) := by
  rw [lookup, eval_dot, List.map_map, ← Fin.sum_univ_def]
  simp [eval_matchKey, funext hi, hkeys.eq_iff, ite_mul]

theorem work_lookup_le (keys : Fin n → Fin w → Bit) (query : Fin w → BinaryFormula I)
    (values : Fin n → BinaryFormula I) (q v : ℕ) (hq : ∀ j, work (query j) ≤ q)
    (hv : ∀ i, work (values i) ≤ v) :
    work (lookup keys query values) ≤ 1 + n * (1 + w * (q + 5) + v + 2) := by
  unfold lookup
  have ht : ∀ p ∈ (List.finRange n).map (fun i => (matchKey query (keys i), values i)),
      work p.1 + work p.2 ≤ 1 + w * (q + 5) + v := by
    intro p hp
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hp
    exact Nat.add_le_add (work_matchKey_le query (keys i) q hq) (hv i)
  simpa only [List.length_map, List.length_finRange] using work_dot_le _ _ ht

end BinaryFormula

end QLDPCEncoding
