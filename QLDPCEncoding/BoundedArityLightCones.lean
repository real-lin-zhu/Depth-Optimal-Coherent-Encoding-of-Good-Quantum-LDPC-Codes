import Mathlib.Data.Finset.Card
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Light cones for disjoint gates of bounded arity

Each layer relates a wire to itself and to the other wires in its gate.
The relation is symmetric, so traversing layers backwards bounds how
many inputs can influence the retained outputs.
-/

namespace QLDPCEncoding

structure GateNeighborhood (I : Type) [DecidableEq I] (arity : ℕ) where
  neighbors : I → Finset I
  self_mem : ∀ i, i ∈ neighbors i
  symmetric : ∀ {i j}, j ∈ neighbors i → i ∈ neighbors j
  card_le : ∀ i, (neighbors i).card ≤ arity

namespace GateNeighborhood

variable {I : Type} [DecidableEq I] {arity : ℕ}

def grow (p : GateNeighborhood I arity) (s : Finset I) : Finset I := s.biUnion p.neighbors

theorem subset_grow (p : GateNeighborhood I arity) (s : Finset I) : s ⊆ p.grow s :=
  fun i hi => Finset.mem_biUnion.mpr ⟨i, hi, p.self_mem i⟩

theorem card_grow_le (p : GateNeighborhood I arity) (s : Finset I) : (p.grow s).card ≤ arity * s.card := by
  calc
    _ ≤ ∑ i ∈ s, (p.neighbors i).card := Finset.card_biUnion_le
    _ ≤ ∑ _i ∈ s, arity := Finset.sum_le_sum (fun i _ => p.card_le i)
    _ = _ := (Finset.sum_const_nat (fun _ _ => rfl)).trans (Nat.mul_comm _ _)

def cone (layers : List (GateNeighborhood I arity)) (s : Finset I) : Finset I :=
  layers.foldl (fun t p => p.grow t) s

theorem card_cone_le (layers : List (GateNeighborhood I arity)) (s : Finset I) :
    (cone layers s).card ≤ arity ^ layers.length * s.card := by
  induction layers generalizing s with
  | nil => simp [cone]
  | cons p layers ih =>
    change (cone layers (p.grow s)).card ≤ arity ^ (layers.length + 1) * s.card
    calc
      _ ≤ arity ^ layers.length * (p.grow s).card := ih _
      _ ≤ arity ^ layers.length * (arity * s.card) := Nat.mul_le_mul_left _ (p.card_grow_le s)
      _ = _ := by rw [pow_succ, Nat.mul_assoc]

private theorem disjoint_grow_iff (p : GateNeighborhood I arity) (s t : Finset I) :
    Disjoint (p.grow s) t ↔ Disjoint s (p.grow t) := by
  simp only [grow, Finset.disjoint_left, Finset.mem_biUnion]
  constructor
  · intro h i hi ⟨j, hj, hij⟩
    exact h ⟨i, hi, p.symmetric hij⟩ hj
  · intro h i ⟨j, hj, hij⟩ hi
    exact h hj ⟨i, hi, p.symmetric hij⟩

theorem disjoint_cone_iff (layers : List (GateNeighborhood I arity)) (s t : Finset I) :
    Disjoint (cone layers s) t ↔ Disjoint s (cone layers.reverse t) := by
  induction layers generalizing s with
  | nil => rfl
  | cons p layers ih =>
    change Disjoint (cone layers (p.grow s)) t ↔ _
    rw [ih, disjoint_grow_iff]
    simp [cone, List.reverse_cons, List.foldl_append]

variable [Fintype I]

theorem inputs_reaching_measured_card_le (layers : List (GateNeighborhood I arity)) (measured : Finset I) :
    (Finset.univ.filter fun i => ¬Disjoint (cone layers {i}) measured).card ≤ arity ^ layers.length * measured.card := by
  classical
  have hset : (Finset.univ.filter fun i => ¬Disjoint (cone layers {i}) measured) = cone layers.reverse measured := by
    ext i
    simp [disjoint_cone_iff, Finset.disjoint_singleton_left]
  rw [hset]
  simpa only [List.length_reverse] using card_cone_le layers.reverse measured

theorem sum_measured_cones_sq_le (layers : List (GateNeighborhood I arity)) (measured : Finset I) :
    (∑ i : I, (cone layers {i} ∩ measured).card ^ 2) ≤ arity ^ (3 * layers.length) * measured.card := by
  classical
  let active := Finset.univ.filter fun i => ¬Disjoint (cone layers {i}) measured
  have hsum : (∑ i : I, (cone layers {i} ∩ measured).card ^ 2) =
      ∑ i ∈ active, (cone layers {i} ∩ measured).card ^ 2 := by
    dsimp only [active]
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi : Disjoint (cone layers {i}) measured
    · simp [hi, Finset.disjoint_iff_inter_eq_empty.mp hi]
    · simp only [if_pos hi]
  have hcone (i : I) : (cone layers {i} ∩ measured).card ≤ arity ^ layers.length :=
    (Finset.card_le_card Finset.inter_subset_left).trans (by simpa using card_cone_le layers ({i} : Finset I))
  rw [hsum]
  calc
    _ ≤ ∑ _i ∈ active, (arity ^ layers.length) ^ 2 :=
      Finset.sum_le_sum fun i _ => Nat.pow_le_pow_left (hcone i) 2
    _ = active.card * (arity ^ layers.length) ^ 2 := Finset.sum_const_nat fun _ _ => rfl
    _ ≤ (arity ^ layers.length * measured.card) * (arity ^ layers.length) ^ 2 :=
      Nat.mul_le_mul_right _ (inputs_reaching_measured_card_le layers measured)
    _ = _ := by
      rw [mul_comm 3, pow_mul, show (3 : ℕ) = 1 + 2 from rfl, pow_add, pow_one]
      ac_rfl

end GateNeighborhood

end QLDPCEncoding
