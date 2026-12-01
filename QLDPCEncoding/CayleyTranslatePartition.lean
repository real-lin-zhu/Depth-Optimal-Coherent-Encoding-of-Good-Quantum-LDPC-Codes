import QLDPCEncoding.CayleyBoundaries
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Partitions from translates of a small set

Double counting the translate choices gives a deterministic averaging
argument. At each step remove a translate's intersection with the
remaining vertices. Charge a crossing only at its first removed endpoint.
-/

namespace QLDPCEncoding

variable {G : Type*} [Group G] [Fintype G] [DecidableEq G]

def insideCayleyMoves (S U : Finset G) : Finset (G × G) :=
  (S.product U).filter (fun p => p.1 * p.2 ∈ U)

omit [Fintype G] in
theorem mem_insideCayleyMoves {S U : Finset G} {p : G × G} :
    p ∈ insideCayleyMoves S U ↔ p.1 ∈ S ∧ p.2 ∈ U ∧ p.1 * p.2 ∈ U := by
  simp [insideCayleyMoves, and_assoc]

def cayleyColorCrossings {C : Type*} [DecidableEq C] (S U : Finset G) (color : G → C) : Finset (G × G) :=
  (insideCayleyMoves S U).filter (fun p => color p.2 ≠ color (p.1 * p.2))

private def translateCut (S U B : Finset G) (t : G) : Finset (G × G) :=
  cayleyColorCrossings S U (fun x => decide (x ∈ rightTranslate B t))

private theorem card_translates_cover (B : Finset G) (x : G) :
    (Finset.univ.filter fun t : G => x ∈ rightTranslate B t).card = B.card := by
  let e : G ≃ G := (Equiv.inv G).trans (Equiv.mulLeft x)
  apply Finset.card_bijective e e.bijective
  intro t
  simp [e]

private theorem card_translates_separate (B : Finset G) (p : G × G) :
    (Finset.univ.filter fun t : G => decide (p.2 ∈ rightTranslate B t) ≠
      decide (p.1 * p.2 ∈ rightTranslate B t)).card =
      (Finset.univ.filter fun y : G => decide (y ∈ B) ≠ decide (p.1 * y ∈ B)).card := by
  let e : G ≃ G := (Equiv.inv G).trans (Equiv.mulLeft p.2)
  apply Finset.card_bijective e e.bijective
  intro t
  simp [e, mul_assoc]

private theorem sum_card_removed (U B : Finset G) :
    (∑ t : G, (U ∩ rightTranslate B t).card) = U.card * B.card := by
  have he (t : G) : U ∩ rightTranslate B t = U.filter (fun x => x ∈ rightTranslate B t) := by
    ext x
    simp
  simp only [he]
  rw [sum_card_filter_swap Finset.univ U (fun t x => x ∈ rightTranslate B t)]
  simp only [card_translates_cover, Finset.sum_const, Nat.nsmul_eq_mul]

private theorem sum_card_translateCut_le (S U B : Finset G) :
    (∑ t : G, (translateCut S U B t).card) ≤ U.card * (cayleyCrossings S B).card := by
  let count (s : G) := (Finset.univ.filter fun x : G => decide (x ∈ B) ≠ decide (s * x ∈ B)).card
  unfold translateCut cayleyColorCrossings
  rw [sum_card_filter_swap Finset.univ (insideCayleyMoves S U)
    (fun t p => decide (p.2 ∈ rightTranslate B t) ≠ decide (p.1 * p.2 ∈ rightTranslate B t))]
  simp only [card_translates_separate]
  change (∑ p ∈ insideCayleyMoves S U, count p.1) ≤ _
  calc
    _ ≤ ∑ p ∈ S.product U, count p.1 := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (by simp)
    _ = ∑ s ∈ S, ∑ _x ∈ U, count s := Finset.sum_product S U _
    _ = U.card * (cayleyCrossings S B).card := by
      rw [card_cayleyCrossings_eq_sum, Finset.mul_sum]
      simp only [Finset.sum_const, Nat.nsmul_eq_mul, count]

private theorem exists_affordable_translate (S U B : Finset G) (hU : U.Nonempty) (hB : B.Nonempty) :
    ∃ t : G, (U ∩ rightTranslate B t).Nonempty ∧
      (translateCut S U B t).card * B.card ≤ (U ∩ rightTranslate B t).card * (cayleyCrossings S B).card := by
  let removed (t : G) := U ∩ rightTranslate B t
  let d := (cayleyCrossings S B).card
  change ∃ t, (removed t).Nonempty ∧ (translateCut S U B t).card * B.card ≤ (removed t).card * d
  by_contra h
  simp only [not_exists, not_and, not_le] at h
  obtain ⟨x, hx⟩ := hU
  obtain ⟨b, hb⟩ := hB
  let t := b⁻¹ * x
  have ht : (removed t).Nonempty := ⟨x, Finset.mem_inter.mpr ⟨hx, by simpa [t, mul_assoc] using hb⟩⟩
  have hPointwise (s : G) : (removed s).card * d ≤ (translateCut S U B s).card * B.card := by
    by_cases hs : (removed s).Nonempty
    · exact (h s hs).le
    · simp [Finset.not_nonempty_iff_eq_empty.mp hs]
  have hsum := Finset.sum_lt_sum (fun s (_ : s ∈ (Finset.univ : Finset G)) => hPointwise s)
    ⟨t, Finset.mem_univ _, h t ht⟩
  rw [← Finset.sum_mul, ← Finset.sum_mul, sum_card_removed U B] at hsum
  have hbound := Nat.mul_le_mul_right B.card (sum_card_translateCut_le S U B)
  exact hsum.not_ge (by simpa only [d, Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using hbound)

private theorem exists_cayleyPartition_on (S B : Finset G) (hB : B.Nonempty) (U : Finset G) :
    ∃ color : G → G, (∀ x ∈ U, x ∈ rightTranslate B (color x)) ∧
      (cayleyColorCrossings S U color).card * B.card ≤ U.card * (cayleyCrossings S B).card := by
  suffices h : ∀ n : ℕ, ∀ U : Finset G, U.card = n → ∃ color : G → G,
      (∀ x ∈ U, x ∈ rightTranslate B (color x)) ∧
        (cayleyColorCrossings S U color).card * B.card ≤ U.card * (cayleyCrossings S B).card from h _ U rfl
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro U hU
    by_cases hn : U.Nonempty
    · obtain ⟨t, ht, hAffordable⟩ := exists_affordable_translate S U B hn hB
      let R := U ∩ rightTranslate B t
      let rest := U \ R
      let d := (cayleyCrossings S B).card
      have hc : rest.card + R.card = U.card := Finset.card_sdiff_add_card_eq_card Finset.inter_subset_left
      have hrest : rest.card < n := (Nat.lt_add_of_pos_right ht.card_pos).trans_eq (hc.trans hU)
      obtain ⟨old, hOld, hCount⟩ := ih rest.card hrest rest rfl
      let color (x : G) : G := if x ∈ R then t else old x
      refine ⟨color, ?_, ?_⟩
      · intro x hx
        change x ∈ rightTranslate B (if x ∈ R then t else old x)
        by_cases hR : x ∈ R
        · rw [if_pos hR]
          exact (Finset.mem_inter.mp hR).2
        · rw [if_neg hR]
          exact hOld x (Finset.mem_sdiff.mpr ⟨hx, hR⟩)
      have hs : cayleyColorCrossings S U color ⊆ translateCut S U B t ∪ cayleyColorCrossings S rest old := by
        intro p hp
        obtain ⟨hi, hColor⟩ := Finset.mem_filter.mp hp
        obtain ⟨hs, hx, hy⟩ := mem_insideCayleyMoves.mp hi
        have he (x : G) (hx : x ∈ U) : x ∈ R ↔ x ∈ rightTranslate B t := by simp [R, hx]
        by_cases hx' : p.2 ∈ R <;> by_cases hy' : p.1 * p.2 ∈ R
        · exact (hColor (by simp [color, hx', hy'])).elim
        · apply Finset.mem_union_left
          have hPos := (he _ hx).mp hx'
          have hNeg : p.1 * p.2 ∉ rightTranslate B t := fun h => hy' ((he _ hy).mpr h)
          exact Finset.mem_filter.mpr ⟨hi, by simp only [hPos, hNeg, decide_true, decide_false] <;> decide⟩
        · apply Finset.mem_union_left
          have hPos := (he _ hy).mp hy'
          have hNeg : p.2 ∉ rightTranslate B t := fun h => hx' ((he _ hx).mpr h)
          exact Finset.mem_filter.mpr ⟨hi, by simp only [hPos, hNeg, decide_true, decide_false] <;> decide⟩
        · apply Finset.mem_union_right
          exact Finset.mem_filter.mpr ⟨mem_insideCayleyMoves.mpr ⟨hs,
            Finset.mem_sdiff.mpr ⟨hx, hx'⟩, Finset.mem_sdiff.mpr ⟨hy, hy'⟩⟩, by simpa [color, hx', hy'] using hColor⟩
      calc
        _ ≤ ((translateCut S U B t).card + (cayleyColorCrossings S rest old).card) * B.card :=
          Nat.mul_le_mul_right _ ((Finset.card_le_card hs).trans (Finset.card_union_le _ _))
        _ ≤ R.card * d + rest.card * d := by
          rw [Nat.add_mul]
          exact Nat.add_le_add hAffordable hCount
        _ = _ := by rw [← Nat.add_mul, Nat.add_comm R.card, hc]
    · have hEmpty : U = ∅ := Finset.not_nonempty_iff_eq_empty.mp hn
      subst U
      exact ⟨fun _ => 1, by simp, by simp [cayleyColorCrossings]⟩

/-- Each cell lies in a right translate of the chosen set, and the
directed crossings of the partition obey the finite averaging bound. -/
theorem exists_smallCayleyPartition (S B : Finset G) (hB : B.Nonempty) :
    ∃ color : G → G, (∀ x, x ∈ rightTranslate B (color x)) ∧
      (cayleyColorCrossings S Finset.univ color).card * B.card ≤ Fintype.card G * (cayleyCrossings S B).card := by
  simpa only [Finset.mem_univ, forall_const, Finset.card_univ] using
    exists_cayleyPartition_on S B hB (Finset.univ : Finset G)

end QLDPCEncoding
