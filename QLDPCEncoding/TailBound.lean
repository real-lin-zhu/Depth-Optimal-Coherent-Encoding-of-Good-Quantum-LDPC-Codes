import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

namespace QLDPCEncoding.TailEvaluation
open Finset Real

/-- The unnormalized exponential moment of the signed imbalance. -/
theorem moment {I : Type} (S : Finset I) (t : ℝ) :
    ∑ A ∈ S.powerset, Real.exp (t * ((S.card : ℝ) - 2*A.card)) =
      (2 * Real.cosh t) ^ S.card := by
  have he := Finset.prod_one_add (f := fun _ : I => Real.exp (-2*t)) S
  simp only [prod_const] at he
  calc
    _ = ∑ A ∈ S.powerset, Real.exp t ^ S.card * Real.exp (-2*t) ^ A.card := by
      apply sum_congr rfl
      intro a _
      rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add]
      congr 1
      ring
    _ = _ := by
      rw [← Finset.mul_sum, ← he, ← mul_pow]
      congr 1
      rw [Real.cosh_eq,mul_add,mul_one,← Real.exp_add,show t + -2*t = -t by ring]
      ring

/-- Markov's bound with either sign of the tilt, covering both degree tails. -/
theorem tail {I : Type} (S : Finset I) (D : ℝ) (hD : 0 ≤ D)
    (hm : 0 < (S.card : ℝ)) (T : Finset (Finset I)) (ht : T ⊆ S.powerset)
    (sign : ℝ) (hs : sign ^ 2 = 1)
    (h : ∀ a ∈ T, D ≤ sign * (S.card / 2 - (a.card : ℝ))) :
    (T.card : ℝ) ≤ 2 ^ S.card * Real.exp (-2 * D ^ 2 / S.card) := by
  let m : ℝ := S.card
  let t := 2 * D / m
  have ht0 : 0 ≤ t := div_nonneg (by positivity) hm.le
  have ht1 : ∀ a ∈ T, Real.exp (t * (2*D)) ≤
      Real.exp (sign*t * (m - 2*a.card)) := by
    intro a ha
    apply Real.exp_le_exp.mpr
    have ha' : D ≤ sign * (m / 2 - a.card) := h a ha
    nlinarith [mul_le_mul_of_nonneg_left ha' ht0]
  apply le_of_mul_le_mul_right _ (Real.exp_pos (t * (2*D)))
  calc
    _ = ∑ _a ∈ T, Real.exp (t * (2*D)) := by simp
    _ ≤ ∑ a ∈ T, Real.exp (sign*t * (m - 2*a.card)) := sum_le_sum ht1
    _ ≤ ∑ a ∈ S.powerset, Real.exp (sign*t * (m - 2*a.card)) :=
      sum_le_sum_of_subset_of_nonneg ht (fun _ _ _ => (Real.exp_pos _).le)
    _ = (2 * Real.cosh (sign*t)) ^ S.card := moment S _
    _ ≤ (2 * Real.exp ((sign*t)^2 / 2)) ^ S.card :=
      pow_le_pow_left₀ (mul_nonneg (by norm_num) (Real.cosh_pos _).le)
        (mul_le_mul_of_nonneg_left (Real.cosh_le_exp_half_sq _) (by norm_num)) _
    _ = _ := by
      rw [mul_pow 2,← Real.exp_nat_mul,mul_assoc,← Real.exp_add,mul_pow sign,hs]
      congr 2
      unfold t m
      field_simp
      ring

/-- With a logarithmic factor in the width, even a fixed polynomial
overhead per retained index fits in the full table volume. -/
theorem absorb (m c D : ℝ) (k : ℕ) (hm : 1 ≤ m) (hc : 0 < c)
    (h : Real.log c + k * Real.log m ≤ 2 * D ^ 2 / m) :
    c * m ^ k * Real.exp (-2 * D ^ 2 / m) ≤ 1 := by
  have hp : 0 < m := zero_lt_one.trans_le hm
  have he : c * m ^ k = Real.exp (Real.log c + k * Real.log m) := by
    rw [Real.exp_add, Real.exp_nat_mul, Real.exp_log hc, Real.exp_log hp]
  rw [he, ← Real.exp_add, Real.exp_le_one_iff]
  rw [neg_mul, neg_div, ← sub_eq_add_neg]
  exact sub_nonpos.mpr h

/-- Charging the combined child volume over any finite recursion. -/
theorem volume (V : ℕ → ℝ) (q δ : ℝ) (h0 : V 0 ≤ q) (hv : ∀ j, 0 ≤ V j)
    (hc : ∀ j, V (j+1) ≤ (1 - 2*δ) * V j) (n : ℕ) :
    2*δ * ∑ j ∈ range n, V j ≤ q := by
  suffices 2*δ * ∑ j ∈ range n, V j + V n ≤ q by linarith [hv n]
  induction n with
  | zero => simpa
  | succ n ih =>
    rw [sum_range_succ]
    linarith [hc n]

end QLDPCEncoding.TailEvaluation
