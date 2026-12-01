import QLDPCEncoding.TannerProductExpansion
import QEC.Coding.QuantumTanner.Goodness

/-!
# Product expansion from support covers of light words

A cover whose sizes are below the two distances gives an actual
decomposition into supported code lines. Heavy words can use all
the lines, so only the small-weight cover bound needs to be proved.
-/

namespace QLDPCEncoding.Tanner

open QEC.Coding QEC.Coding.QuantumTanner

noncomputable section

variable {A B : Type} [Fintype A] [Fintype B]

/-- The support-cover criterion for the manuscript's line-count
product-expansion norm. -/
theorem hasProductExpansion_of_small_covers (CA : LinearCode Bit A) (CB : LinearCode Bit B)
    (dA dB : ℕ) (hA : HasMinimumDistanceAtLeast CA dA) (hB : HasMinimumDistanceAtLeast CB dB)
    (lineWeight : ℝ) (hpos : 0 ≤ lineWeight)
    (hcover : ∀ x ∈ (dualTensorCode CA CB).carrier,
      (HammingWeight x : ℝ) < lineWeight * ((Fintype.card A : ℝ) + Fintype.card B) →
      ∃ (rows : Finset A) (columns : Finset B),
        rows.card < dA ∧ columns.card < dB ∧ SupportCovered x rows columns ∧
          lineWeight * ((rows.card : ℝ) + columns.card) ≤ HammingWeight x) :
    HasProductExpansion CA CB lineWeight := by
  classical
  intro x hx
  by_cases hlight : (HammingWeight x : ℝ) < lineWeight * ((Fintype.card A : ℝ) + Fintype.card B)
  · obtain ⟨rows, cols, hr, hc, hsup, hwt⟩ := hcover x hx hlight
    obtain ⟨r, c, hrmem, hcmem, heq, hrout, hcout⟩ :=
      exists_supported_decomposition_of_cover CA CB dA dB hA hB x hx rows cols hr hc hsup
    have hnr : activeRows r ≤ rows.card := by
      unfold activeRows
      apply Finset.card_le_card
      intro i hi
      by_contra hn
      exact (Finset.mem_filter.mp hi).2 (hrout i hn)
    have hnc : activeColumns c ≤ cols.card := by
      unfold activeColumns
      apply Finset.card_le_card
      intro j hj
      by_contra hn
      exact (Finset.mem_filter.mp hj).2 (hcout j hn)
    refine ⟨c, r, hcmem, hrmem, (add_comm _ _).trans heq.symm, ?_⟩
    have hn : (activeColumns c : ℝ) + activeRows r ≤ (rows.card : ℝ) + cols.card := by
      exact_mod_cast (Nat.add_le_add hnc hnr).trans_eq (Nat.add_comm _ _)
    exact (mul_le_mul_of_nonneg_left hn hpos).trans hwt
  · have hmem : x ∈ (columnCode (B := B) CA).carrier ⊔ (rowCode (A := A) CB).carrier := hx
    obtain ⟨c, hc, r, hr, heq⟩ := Submodule.mem_sup.mp hmem
    refine ⟨c, r, hc, hr, heq, ?_⟩
    have hnc : activeColumns c ≤ Fintype.card B := Finset.card_le_univ _
    have hnr : activeRows r ≤ Fintype.card A := Finset.card_le_univ _
    have hn : (activeColumns c : ℝ) + activeRows r ≤ (Fintype.card A : ℝ) + Fintype.card B := by
      exact_mod_cast (Nat.add_le_add hnc hnr).trans_eq (Nat.add_comm _ _)
    exact (mul_le_mul_of_nonneg_left hn hpos).trans (le_of_not_gt hlight)

end

end QLDPCEncoding.Tanner
