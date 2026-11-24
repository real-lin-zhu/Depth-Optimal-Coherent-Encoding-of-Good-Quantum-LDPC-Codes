import Mathlib.Data.Finset.Card
import Mathlib.Data.Nat.Log

/-!
# The parallel support bound

A layer of disjoint two-qubit interactions has one partner per wire.
Every possible new support site is the partner of an old site.
-/

namespace QLDPCEncoding

variable {Q : Type*} [DecidableEq Q]

def growSupport (p : Equiv.Perm Q) (s : Finset Q) : Finset Q := s ∪ s.image p

theorem card_growSupport_le (p : Equiv.Perm Q) (s : Finset Q) :
    (growSupport p s).card ≤ 2 * s.card := by
  calc
    _ ≤ s.card + (s.image p).card := Finset.card_union_le _ _
    _ ≤ s.card + s.card := Nat.add_le_add_left Finset.card_image_le _
    _ = _ := by omega

theorem card_lightCone_le (layers : List (Equiv.Perm Q)) (s : Finset Q) :
    (layers.foldl (fun t p => growSupport p t) s).card ≤ 2 ^ layers.length * s.card := by
  induction layers generalizing s with
  | nil => simp
  | cons p layers ih =>
    simp only [List.foldl_cons, List.length_cons]
    refine (ih (growSupport p s)).trans ?_
    rw [Nat.pow_succ, Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ (card_growSupport_le p s)

theorem depth_lower_bound (layers : List (Equiv.Perm Q)) (q : Q) (d : ℕ)
    (h : d ≤ (layers.foldl (fun t p => growSupport p t) {q}).card) :
    Nat.clog 2 d ≤ layers.length := by
  apply Nat.clog_le_of_le_pow
  exact h.trans (by simpa using card_lightCone_le layers {q})

end QLDPCEncoding
