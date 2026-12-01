import Mathlib.Data.Finset.Basic
import Lean.Elab.Tactic.Omega

/-!
# Bounded-fan-in formulas for local lookup tables
-/

namespace QLDPCEncoding

/-- Each internal node is a Boolean gate with exactly two input wires. -/
inductive BooleanFormula (I : Type*) where
  | input (i : I)
  | constant (b : Bool)
  | gate (op : Bool → Bool → Bool) (left right : BooleanFormula I)

namespace BooleanFormula

variable {I J : Type*}

def eval (inputs : I → Bool) : BooleanFormula I → Bool
  | input i => inputs i
  | constant b => b
  | gate op lhs rhs => op (eval inputs lhs) (eval inputs rhs)

/-- Count every node, including input and constant incidences. -/
def size : BooleanFormula I → ℕ
  | input _ => 1
  | constant _ => 1
  | gate _ lhs rhs => size lhs + size rhs + 1

def depth : BooleanFormula I → ℕ
  | input _ => 0
  | constant _ => 0
  | gate _ lhs rhs => max (depth lhs) (depth rhs) + 1

def relabel (f : I → J) : BooleanFormula I → BooleanFormula J
  | input i => input (f i)
  | constant b => constant b
  | gate op lhs rhs => gate op (relabel f lhs) (relabel f rhs)

@[simp] theorem eval_relabel (f : I → J) (x : J → Bool) (p : BooleanFormula I) :
    (p.relabel f).eval x = p.eval (x ∘ f) := by
  induction p <;> simp [relabel, eval, *]

@[simp] theorem size_relabel (f : I → J) (p : BooleanFormula I) : (p.relabel f).size = p.size := by
  induction p <;> simp [relabel, size, *]

@[simp] theorem depth_relabel (f : I → J) (p : BooleanFormula I) : (p.relabel f).depth = p.depth := by
  induction p <;> simp [relabel, depth, *]

def mux (i : I) (yes no : BooleanFormula I) : BooleanFormula I :=
  gate (· || ·) (gate (· && ·) (input i) yes) (gate (fun b y => !b && y) (input i) no)

theorem eval_mux (x : I → Bool) (i : I) (yes no : BooleanFormula I) :
    (mux i yes no).eval x = if x i then yes.eval x else no.eval x := by
  cases h : x i <;> simp [mux, eval, h]

variable [DecidableEq I]

/-- Compile a table by fixing one input for each branch. -/
def lookup : List I → ((I → Bool) → Bool) → BooleanFormula I
  | [], f => constant (f (fun _ => false))
  | i :: rest, f => mux i (lookup rest (fun x => f (Function.update x i true)))
      (lookup rest (fun x => f (Function.update x i false)))

theorem eval_lookup (order : List I) (f : (I → Bool) → Bool)
    (hf : ∀ x y, (∀ i ∈ order, x i = y i) → f x = f y) (x : I → Bool) :
    (lookup order f).eval x = f x := by
  induction order generalizing f with
  | nil =>
    exact hf (fun _ => false) x (fun i hi => (List.not_mem_nil hi).elim)
  | cons i rest ih =>
    have hbranch (b : Bool) (y z : I → Bool) (h : ∀ j ∈ rest, y j = z j) :
        f (Function.update y i b) = f (Function.update z i b) := by
      apply hf
      intro j hj
      by_cases e : j = i
      · subst j
        simp
      · simp only [Function.update_of_ne e]
        exact h j ((List.mem_cons.mp hj).resolve_left e)
    rw [lookup, eval_mux, ih _ (hbranch true), ih _ (hbranch false)]
    suffices h : f (Function.update x i (x i)) = f x by
      cases e : x i <;> simpa only [e, Bool.false_eq_true, if_false, ite_true] using h
    apply hf
    intro j _
    by_cases e : j = i
    · subst j
      simp
    · exact Function.update_of_ne e _ _

theorem lookup_size (order : List I) (f : (I → Bool) → Bool) :
    (lookup order f).size + 5 ≤ 6 * 2 ^ order.length := by
  induction order generalizing f with
  | nil => simp [lookup, size]
  | cons i rest ih =>
    have htrue := ih (fun x => f (Function.update x i true))
    have hfalse := ih (fun x => f (Function.update x i false))
    simp only [lookup, mux, size, List.length_cons, Nat.pow_succ]
    omega

theorem lookup_depth (order : List I) (f : (I → Bool) → Bool) :
    (lookup order f).depth ≤ 2 * order.length := by
  induction order generalizing f with
  | nil => simp [lookup, depth]
  | cons i rest ih =>
    have ht := ih (fun x => f (Function.update x i true))
    have hf := ih (fun x => f (Function.update x i false))
    simp [lookup, mux, depth]
    omega

end BooleanFormula

end QLDPCEncoding
