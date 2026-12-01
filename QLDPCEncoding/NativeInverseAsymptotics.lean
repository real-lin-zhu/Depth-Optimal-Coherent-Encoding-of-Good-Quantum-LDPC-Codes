import QLDPCEncoding.NativeInverseBoundsFamily
import Mathlib.Analysis.Asymptotics.Defs
import Mathlib.Order.Filter.AtTopBot.Tendsto

/-!
# Eventual rigidity and feedback bounds on growing native groups
-/

namespace QLDPCEncoding

open Asymptotics Filter

noncomputable section

variable {I : Type*} {l : Filter I}

/-- Linear entry edits and sublinear rank correction force linear
treewidth for all sufficiently large groups. -/
theorem inverseWidth_eventually_linear {g width rank edits : I → ℕ} {κ : ℝ}
    (hκ : 0 < κ) (hg : Tendsto g l atTop)
    (hTrade : ∀ᶠ i in l, κ * (g i : ℝ) ^ 2 ≤
      ((width i : ℝ) + rank i + 1) * ((g i : ℝ) + edits i))
    (hEdits : (fun i => (edits i : ℝ)) =O[l] fun i => (g i : ℝ))
    (hRank : (fun i => (rank i : ℝ)) =o[l] fun i => (g i : ℝ)) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ i in l, c * (g i : ℝ) ≤ (width i : ℝ) := by
  obtain ⟨D, hD, hEdit⟩ := hEdits.exists_pos
  let c := κ / (2 * (1 + D))
  have hc : 0 < c := by dsimp [c]; positivity
  obtain ⟨cutoff, hCutoff⟩ := exists_nat_ge (2 / c)
  refine ⟨c, hc, ?_⟩
  filter_upwards [hTrade, hEdit.bound, hRank.def (half_pos hc), hg.eventually_ge_atTop cutoff,
    hg.eventually_ge_atTop 1] with i hT hE hR hG hPos
  have hg' : (cutoff : ℝ) ≤ g i := by exact_mod_cast hG
  have hLarge := (div_le_iff₀ hc).mp (hCutoff.trans hg')
  have hRankSmall : (rank i : ℝ) ≤ (c / 2) * g i := by simpa only [Real.norm_natCast] using hR
  have hr : (rank i : ℝ) + 1 ≤ c * g i := by linarith only [hLarge, hRankSmall]
  exact inverseWidth_of_linear_edits_and_small_rank hκ hD.le
    (by exact_mod_cast (show 0 < g i by omega)) (by positivity) (by positivity)
    hT (by simpa only [Real.norm_natCast] using hE) hr

/-- Sublinear block size gives the three eventual hypotheses of the
native feedback bound, for the bin count and fraction chosen once. -/
theorem nativeFeedback_conditions_eventually {g a : I → ℕ} {free c v ell bins : ℕ} {δ : ℝ}
    (hFree : 0 < free) (hδ : 0 < δ) (hg : Tendsto g l atTop)
    (ha : (fun i => (a i : ℝ)) =o[l] fun i => (g i : ℝ)) :
    ∀ᶠ i in l, bins ≤ g i ∧ 4 ≤ δ * (g i : ℝ) ∧
      (a i : ℝ) ≤ nativeFeedbackBlockFraction free c v ell bins δ * g i := by
  have hFraction : 0 < nativeFeedbackBlockFraction free c v ell bins δ :=
    nativeFeedbackBlockFraction_pos hFree hδ
  obtain ⟨cutoff, hCutoff⟩ := exists_nat_ge (4 / δ)
  filter_upwards [hg.eventually_ge_atTop bins, hg.eventually_ge_atTop cutoff, ha.def hFraction] with i hB hG hA
  have hg' : (cutoff : ℝ) ≤ g i := by exact_mod_cast hG
  have hScale := (div_le_iff₀ hδ).mp (hCutoff.trans hg')
  exact ⟨hB, by linarith only [hScale], by simpa only [Real.norm_natCast] using hA⟩

namespace CongruenceSeed

/-- The verified seed-size lower bound in the native family implies
the group-size limit required for the eventual inverse bounds. -/
theorem nativeGroupOrder_tendsto_atTop {g : ℕ → ℕ}
    (hg : ∀ t, Fintype.card (Group (Fin 3) t) ≤ g t) : Tendsto g atTop atTop := by
  rw [tendsto_atTop_atTop]
  intro n
  exact ⟨n, fun t ht => (slThreeSeed_card_ge n t ht).trans (hg t)⟩

end CongruenceSeed

end

end QLDPCEncoding
