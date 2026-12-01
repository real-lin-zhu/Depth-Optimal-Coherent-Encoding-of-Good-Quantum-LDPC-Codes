import QLDPCEncoding.SparseInverse
import Mathlib.Data.Nat.Log

/-!
# Dyadic period choice for an elementary kernel

The permitted period can be chosen below twice the positive integer
threshold. A logarithmic subgroup index gives a logarithmic choice.
-/

namespace QLDPCEncoding

variable {G : Type*} [Group G]

theorem exists_logarithmic_inversePeriod (E : Subgroup G) (he : ∀ e : E, e ^ 2 = 1)
    (hi : Nat.card (G ⧸ E) ≤ Nat.log 2 (Nat.card G)) (r : ℕ) :
    ∃ j : ℕ, inversePeriodBound G r (2 ^ j) ∧ 2 ^ j ≤ 2 + 4 * r * Nat.log 2 (Nat.card G) := by
  let k := max 1 (2 * (r * Nat.card (G ⧸ E)))
  have hk : 0 < k := (by decide : 0 < (1 : ℕ)).trans_le (le_max_left _ _)
  let j := (Nat.log 2 k).succ
  have hj : k < 2 ^ j := Nat.lt_pow_succ_log_self (by decide) k
  have hm : 2 * (r * Nat.card (G ⧸ E)) ≤ k := le_max_right _ _
  refine ⟨j, Or.inr ⟨E, he, hm.trans hj.le⟩, ?_⟩
  let l := Nat.log 2 (Nat.card G)
  have hkl : k ≤ 1 + 2 * (r * l) := max_le (Nat.le_add_right _ _) <|
    (Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left r hi)).trans (Nat.le_add_left _ _)
  calc
    2 ^ j = (2 ^ Nat.log 2 k) * 2 := pow_succ ..
    _ ≤ k * 2 := Nat.mul_le_mul_right _ (Nat.pow_log_le_self _ hk.ne')
    _ ≤ (1 + 2 * (r * l)) * 2 := Nat.mul_le_mul_right _ hkl
    _ = _ := by dsimp only [l]; ring

theorem inversePeriodBound_of_rank_le {r s T : ℕ} (hr : r ≤ s) (hT : inversePeriodBound G s T) :
    inversePeriodBound G r T := by
  rcases hT with h | ⟨E, hE, he⟩
  · exact Or.inl h
  · exact Or.inr ⟨E, hE, (Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right _ hr)).trans he⟩

theorem exists_common_logarithmic_inversePeriod (E : Subgroup G) (he : ∀ e : E, e ^ 2 = 1)
    (hi : Nat.card (G ⧸ E) ≤ Nat.log 2 (Nat.card G)) (r s : ℕ) :
    ∃ j : ℕ, inversePeriodBound G r (2 ^ j) ∧ inversePeriodBound G s (2 ^ j) ∧
      2 ^ j ≤ 2 + 4 * max r s * Nat.log 2 (Nat.card G) := by
  obtain ⟨j, hj, hu⟩ := exists_logarithmic_inversePeriod E he hi (max r s)
  exact ⟨j, inversePeriodBound_of_rank_le (le_max_left _ _) hj,
    inversePeriodBound_of_rank_le (le_max_right _ _) hj, hu⟩

end QLDPCEncoding
