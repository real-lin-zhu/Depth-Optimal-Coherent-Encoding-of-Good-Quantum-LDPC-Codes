import QLDPCEncoding.Algebra
import QLDPCEncoding.BooleanFormula
import Mathlib.Data.Finset.Lattice.Fold

/-!
# Circuit layers with local Boolean formulas

Outputs within a layer can share any of the preceding ports. The cost
counts every formula node and the output incidences.
-/

namespace QLDPCEncoding

noncomputable section

def bitBoolEquiv : Bit ≃ Bool where
  toFun b := decide (b ≠ 0)
  invFun b := if b then 1 else 0
  left_inv b := by
    have h : ∀ x : Bit, x = 0 ∨ x = 1 := by decide
    rcases h b with rfl | rfl <;> decide
  right_inv b := by cases b <;> decide

structure BooleanLayer (I O : Type*) where
  formula : O → BooleanFormula I

namespace BooleanLayer

variable {I O : Type*}

def eval (c : BooleanLayer I O) (x : I → Bool) : O → Bool := fun o => (c.formula o).eval x

def size [Fintype O] (c : BooleanLayer I O) : ℕ := ∑ o, (c.formula o).size

def depth [Fintype O] (c : BooleanLayer I O) : ℕ := Finset.univ.sup fun o => (c.formula o).depth

variable [DecidableEq I]

def ofLookup (f : (I → Bool) → O → Bool) (inputs : O → Finset I) : BooleanLayer I O :=
  ⟨fun o => BooleanFormula.lookup (inputs o).toList (fun x => f x o)⟩

theorem eval_ofLookup (f : (I → Bool) → O → Bool) (inputs : O → Finset I)
    (h : ∀ o x y, (∀ i ∈ inputs o, x i = y i) → f x o = f y o) (x : I → Bool) :
    (ofLookup f inputs).eval x = f x := by
  funext o
  exact BooleanFormula.eval_lookup _ _ (fun x y hxy => h o x y (fun i hi => hxy i (Finset.mem_toList.mpr hi))) x

variable [Fintype O]

theorem size_ofLookup_le (f : (I → Bool) → O → Bool) (inputs : O → Finset I) (k : ℕ)
    (h : ∀ o, (inputs o).card ≤ k) : (ofLookup f inputs).size ≤ Fintype.card O * (6 * 2 ^ k) := by
  calc
    _ ≤ ∑ _o : O, 6 * 2 ^ k := by
      apply Finset.sum_le_sum
      intro o _
      have hp : (inputs o).toList.length ≤ k := by simpa only [Finset.length_toList] using h o
      have hi := BooleanFormula.lookup_size (inputs o).toList (fun x => f x o)
      exact (Nat.le_add_right _ 5).trans (hi.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hp)))
    _ = _ := by simp

theorem depth_ofLookup_le (f : (I → Bool) → O → Bool) (inputs : O → Finset I) (k : ℕ)
    (h : ∀ o, (inputs o).card ≤ k) : (ofLookup f inputs).depth ≤ 2 * k := by
  apply Finset.sup_le
  intro o _
  have hp : (inputs o).toList.length ≤ k := by simpa only [Finset.length_toList] using h o
  exact (BooleanFormula.lookup_depth (inputs o).toList (fun x => f x o)).trans (Nat.mul_le_mul_left _ hp)

end BooleanLayer

namespace BooleanLayer

variable {I J O P : Type*}

def parallel (c : BooleanLayer I O) (d : BooleanLayer J P) : BooleanLayer (I ⊕ J) (O ⊕ P) :=
  ⟨Sum.elim (fun o => (c.formula o).relabel Sum.inl) (fun p => (d.formula p).relabel Sum.inr)⟩

@[simp] theorem eval_parallel_inl (c : BooleanLayer I O) (d : BooleanLayer J P) (x : I ⊕ J → Bool) (o : O) :
    (c.parallel d).eval x (.inl o) = c.eval (x ∘ Sum.inl) o := by
  simp [parallel, eval]

@[simp] theorem eval_parallel_inr (c : BooleanLayer I O) (d : BooleanLayer J P) (x : I ⊕ J → Bool) (p : P) :
    (c.parallel d).eval x (.inr p) = d.eval (x ∘ Sum.inr) p := by
  simp [parallel, eval]

variable [Fintype O] [Fintype P]

theorem size_parallel (c : BooleanLayer I O) (d : BooleanLayer J P) : (c.parallel d).size = c.size + d.size := by
  simp only [size, Fintype.sum_sum_type, parallel, Sum.elim_inl, Sum.elim_inr, BooleanFormula.size_relabel]

theorem depth_parallel_le (c : BooleanLayer I O) (d : BooleanLayer J P) {t : ℕ}
    (hc : c.depth ≤ t) (hd : d.depth ≤ t) : (c.parallel d).depth ≤ t := by
  apply Finset.sup_le
  intro k _
  cases k with
  | inl o =>
    simpa only [parallel, Sum.elim_inl, BooleanFormula.depth_relabel] using
      (Finset.le_sup (f := fun o => (c.formula o).depth) (Finset.mem_univ o)).trans hc
  | inr p =>
    simpa only [parallel, Sum.elim_inr, BooleanFormula.depth_relabel] using
      (Finset.le_sup (f := fun p => (d.formula p).depth) (Finset.mem_univ p)).trans hd

end BooleanLayer

/-- A circuit with an initialization layer followed by repetitions of a
fixed layer and a selection of output ports. -/
structure IteratedBooleanCircuit (I S O : Type*) where
  initial : BooleanLayer I S
  round : BooleanLayer S S
  rounds : ℕ
  output : O → S

namespace IteratedBooleanCircuit

variable {I S O : Type*}

def eval (c : IteratedBooleanCircuit I S O) (x : I → Bool) : O → Bool :=
  fun o => (c.round.eval^[c.rounds]) (c.initial.eval x) (c.output o)

def size [Fintype S] [Fintype O] (c : IteratedBooleanCircuit I S O) : ℕ :=
  c.initial.size + c.rounds * c.round.size + Fintype.card O

def depth [Fintype S] (c : IteratedBooleanCircuit I S O) : ℕ :=
  c.initial.depth + c.rounds * c.round.depth

variable {J T P : Type*}

/-- Run two circuits at the same time with a common number of rounds. -/
def parallel (c : IteratedBooleanCircuit I S O) (d : IteratedBooleanCircuit J T P) :
    IteratedBooleanCircuit (I ⊕ J) (S ⊕ T) (O ⊕ P) where
  initial := c.initial.parallel d.initial
  round := c.round.parallel d.round
  rounds := c.rounds
  output := Sum.map c.output d.output

private theorem iterate_parallel (c : BooleanLayer S S) (d : BooleanLayer T T) (x : S ⊕ T → Bool) (n : ℕ) :
    (c.parallel d).eval^[n] x ∘ Sum.inl = c.eval^[n] (x ∘ Sum.inl) ∧
      (c.parallel d).eval^[n] x ∘ Sum.inr = d.eval^[n] (x ∘ Sum.inr) := by
  induction n with
  | zero => exact ⟨rfl, rfl⟩
  | succ n ih =>
    constructor
    · funext o
      simp only [Function.comp_apply, Function.iterate_succ_apply', BooleanLayer.eval_parallel_inl,
        ih.1]
    · funext p
      simp only [Function.comp_apply, Function.iterate_succ_apply', BooleanLayer.eval_parallel_inr,
        ih.2]

theorem eval_parallel_inl (c : IteratedBooleanCircuit I S O) (d : IteratedBooleanCircuit J T P)
    (x : I ⊕ J → Bool) (o : O) : (c.parallel d).eval x (.inl o) = c.eval (x ∘ Sum.inl) o := by
  have h := congrFun (iterate_parallel c.round d.round ((c.initial.parallel d.initial).eval x) c.rounds).1 (c.output o)
  have hi : (c.initial.parallel d.initial).eval x ∘ Sum.inl = c.initial.eval (x ∘ Sum.inl) :=
    funext (BooleanLayer.eval_parallel_inl c.initial d.initial x)
  rw [hi] at h
  exact h

theorem eval_parallel_inr (c : IteratedBooleanCircuit I S O) (d : IteratedBooleanCircuit J T P)
    (hr : c.rounds = d.rounds) (x : I ⊕ J → Bool) (p : P) : (c.parallel d).eval x (.inr p) = d.eval (x ∘ Sum.inr) p := by
  have h := congrFun (iterate_parallel c.round d.round ((c.initial.parallel d.initial).eval x) c.rounds).2 (d.output p)
  have hi : (c.initial.parallel d.initial).eval x ∘ Sum.inr = d.initial.eval (x ∘ Sum.inr) :=
    funext (BooleanLayer.eval_parallel_inr c.initial d.initial x)
  rw [hi] at h
  change _ = (d.round.eval^[d.rounds]) (d.initial.eval (x ∘ Sum.inr)) (d.output p)
  rw [← hr]
  exact h

variable [Fintype S] [Fintype T]

theorem size_parallel [Fintype O] [Fintype P] (c : IteratedBooleanCircuit I S O) (d : IteratedBooleanCircuit J T P)
    (hr : c.rounds = d.rounds) : (c.parallel d).size = c.size + d.size := by
  simp only [size, parallel, BooleanLayer.size_parallel, Fintype.card_sum, ← hr, Nat.mul_add]
  omega

theorem depth_parallel_le (c : IteratedBooleanCircuit I S O) (d : IteratedBooleanCircuit J T P) (t₀ t₁ : ℕ)
    (hc₀ : c.initial.depth ≤ t₀) (hd₀ : d.initial.depth ≤ t₀) (hc₁ : c.round.depth ≤ t₁) (hd₁ : d.round.depth ≤ t₁) :
    (c.parallel d).depth ≤ t₀ + c.rounds * t₁ :=
  Nat.add_le_add (BooleanLayer.depth_parallel_le _ _ hc₀ hd₀)
    (Nat.mul_le_mul_left _ (BooleanLayer.depth_parallel_le _ _ hc₁ hd₁))

end IteratedBooleanCircuit

end

end QLDPCEncoding
