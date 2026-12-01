import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Order.Lattice.Nat
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The parallel decoder stopping round

The stopping rule uses the first round at which the geometric term is
below one half. For a fixed contraction factor, its round count is bounded
by a constant times the binary logarithm of the block length.
-/

namespace QLDPCEncoding

noncomputable section

/-- The first round whose geometric error term is less than one half. -/
def parallelStoppingRounds (q : ℝ) (n : ℕ) : ℕ := sInf {j : ℕ | q ^ j * (n : ℝ) < 1 / 2}

private theorem exists_sufficient_log_rounds {q : ℝ} (hq : 0 ≤ q) (hq₁ : q < 1) :
    ∃ k : ℕ, ∀ n : ℕ, q ^ (k * (Nat.log 2 n + 2)) * (n : ℝ) < 1 / 2 := by
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (by norm_num : (0 : ℝ) < 1 / 2) hq₁
  refine ⟨k, fun n => ?_⟩
  let l := Nat.log 2 n
  have hn : (n : ℝ) < (2 : ℝ) ^ (l + 1) := by
    exact_mod_cast Nat.lt_pow_succ_log_self (by decide : 1 < (2 : ℕ)) n
  have he : q ^ (k * (l + 2)) ≤ (1 / 2 : ℝ) ^ (l + 2) := by
    rw [pow_mul]
    exact pow_le_pow_left₀ (pow_nonneg hq k) hk.le _
  calc
    _ ≤ (1 / 2 : ℝ) ^ (l + 2) * n := mul_le_mul_of_nonneg_right he (by positivity)
    _ < (1 / 2 : ℝ) ^ (l + 2) * (2 : ℝ) ^ (l + 1) := mul_lt_mul_of_pos_left hn (by positivity)
    _ = _ := by
      rw [show l + 2 = (l + 1) + 1 by omega, pow_succ]
      calc
        _ = ((1 / 2 : ℝ) * 2) ^ (l + 1) * (1 / 2) := by rw [mul_pow]; ring
        _ = _ := by norm_num

theorem parallelStoppingRounds_spec {q : ℝ} (hq : 0 ≤ q) (hq₁ : q < 1) (n : ℕ) :
    q ^ parallelStoppingRounds q n * (n : ℝ) < 1 / 2 := by
  obtain ⟨k, hk⟩ := exists_sufficient_log_rounds hq hq₁
  change parallelStoppingRounds q n ∈ {j : ℕ | q ^ j * (n : ℝ) < 1 / 2}
  exact Nat.sInf_mem ⟨k * (Nat.log 2 n + 2), hk n⟩

theorem parallelStoppingRounds_le_log {q : ℝ} (hq : 0 ≤ q) (hq₁ : q < 1) :
    ∃ k : ℕ, ∀ n : ℕ, parallelStoppingRounds q n ≤ k * (Nat.log 2 n + 2) := by
  obtain ⟨k, hk⟩ := exists_sufficient_log_rounds hq hq₁
  exact ⟨k, fun n => Nat.sInf_le (hk n)⟩

end

end QLDPCEncoding
