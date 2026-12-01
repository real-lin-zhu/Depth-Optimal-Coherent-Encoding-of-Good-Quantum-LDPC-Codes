import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.Group.Units.Equiv
import Mathlib.Data.Finset.SymmDiff
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Tauto

/-!
# Finite edge boundaries for left Cayley moves
-/

namespace QLDPCEncoding

open scoped symmDiff

section FiniteCounts

variable {U V : Type*} [DecidableEq U] [DecidableEq V]

omit [DecidableEq U] [DecidableEq V] in
theorem sum_card_filter_swap (s : Finset U) (t : Finset V) (P : U → V → Prop) [∀ u v, Decidable (P u v)] :
    (∑ u ∈ s, (t.filter (P u)).card) = ∑ v ∈ t, (s.filter (fun u => P u v)).card := by
  simp only [Finset.card_filter]
  exact Finset.sum_comm

theorem card_symmDiff_triangle (A B C : Finset U) :
    (A ∆ C).card ≤ (A ∆ B).card + (B ∆ C).card := by
  have hs : A ∆ C ⊆ (A ∆ B) ∪ (B ∆ C) := by
    intro x hx
    simp only [Finset.mem_symmDiff, Finset.mem_union] at hx ⊢
    tauto
  exact (Finset.card_le_card hs).trans (Finset.card_union_le _ _)

end FiniteCounts

section Group

variable {G : Type*} [Group G] [Fintype G] [DecidableEq G]

def rightTranslate (B : Finset G) (t : G) : Finset G := B.map (Equiv.mulRight t).toEmbedding

omit [Fintype G] [DecidableEq G] in
@[simp] theorem mem_rightTranslate {B : Finset G} {t x : G} :
    x ∈ rightTranslate B t ↔ x * t⁻¹ ∈ B := by
  rw [rightTranslate, Finset.mem_map]
  constructor
  · rintro ⟨y, hy, rfl⟩
    change y * t * t⁻¹ ∈ B
    simpa only [mul_inv_cancel_right] using hy
  · intro h
    exact ⟨x * t⁻¹, h, by simp⟩

omit [Fintype G] [DecidableEq G] in
@[simp] theorem card_rightTranslate (B : Finset G) (t : G) : (rightTranslate B t).card = B.card :=
  Finset.card_map _

/-- Count every directed transition that crosses the cut. A symmetric
generator set counts both directions of each edge in the cut. -/
def cayleyCrossings (S B : Finset G) : Finset (G × G) :=
  (S.product Finset.univ).filter (fun p => decide (p.2 ∈ B) ≠ decide (p.1 * p.2 ∈ B))

theorem mem_cayleyCrossings {S B : Finset G} {p : G × G} :
    p ∈ cayleyCrossings S B ↔ p.1 ∈ S ∧ ¬(p.2 ∈ B ↔ p.1 * p.2 ∈ B) := by
  simp [cayleyCrossings]

theorem card_cayleyCrossings_eq_sum (S B : Finset G) :
    (cayleyCrossings S B).card = ∑ s ∈ S,
      (Finset.univ.filter fun x : G => decide (x ∈ B) ≠ decide (s * x ∈ B)).card := by
  simp only [cayleyCrossings, Finset.card_filter]
  exact Finset.sum_product S Finset.univ _

@[simp] theorem card_cayleyCrossings_rightTranslate (S B : Finset G) (t : G) :
    (cayleyCrossings S (rightTranslate B t)).card = (cayleyCrossings S B).card := by
  symm
  let e : G × G ≃ G × G := (Equiv.refl G).prodCongr (Equiv.mulRight t)
  apply Finset.card_bijective e e.bijective
  rintro ⟨s, x⟩
  simp [mem_cayleyCrossings, e, mul_assoc]

theorem card_cayleyCrossings_inter_le (S B C : Finset G) :
    (cayleyCrossings S (B ∩ C)).card ≤ (cayleyCrossings S B).card + (cayleyCrossings S C).card := by
  have hs : cayleyCrossings S (B ∩ C) ⊆ cayleyCrossings S B ∪ cayleyCrossings S C := by
    intro p hp
    simp only [mem_cayleyCrossings, Finset.mem_inter, Finset.mem_union] at hp ⊢
    tauto
  exact (Finset.card_le_card hs).trans (Finset.card_union_le _ _)

theorem card_cayleyCrossings_sdiff_le (S B C : Finset G) :
    (cayleyCrossings S (B \ C)).card ≤ (cayleyCrossings S B).card + (cayleyCrossings S C).card := by
  have hs : cayleyCrossings S (B \ C) ⊆ cayleyCrossings S B ∪ cayleyCrossings S C := by
    intro p hp
    simp only [mem_cayleyCrossings, Finset.mem_sdiff, Finset.mem_union] at hp ⊢
    tauto
  exact (Finset.card_le_card hs).trans (Finset.card_union_le _ _)

theorem card_cayleyCrossings_symmDiff_le (S B C : Finset G) :
    (cayleyCrossings S (B ∆ C)).card ≤ (cayleyCrossings S B).card + (cayleyCrossings S C).card := by
  have hs : cayleyCrossings S (B ∆ C) ⊆ cayleyCrossings S B ∪ cayleyCrossings S C := by
    intro p hp
    simp only [mem_cayleyCrossings, Finset.mem_symmDiff, Finset.mem_union] at hp ⊢
    tauto
  exact (Finset.card_le_card hs).trans (Finset.card_union_le _ _)

end Group

end QLDPCEncoding
