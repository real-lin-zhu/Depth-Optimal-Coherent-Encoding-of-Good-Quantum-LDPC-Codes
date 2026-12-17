import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace QLDPCEncoding.TowerCost
open Filter Real
noncomputable section

/-- L₀(x) = x. The manuscript begins indexing at L₁. -/
def iterLog : ℕ → ℝ → ℝ
  | 0 => id
  | k+1 => fun x => Real.log (iterLog k x)

theorem grows (k : ℕ) : Tendsto (iterLog k) atTop atTop := by
  induction k with
  | zero => exact tendsto_id
  | succ k ih => exact Real.tendsto_log_atTop.comp ih

theorem decrease (k : ℕ) : ∀ᶠ x in atTop, iterLog (k+1) x ≤ iterLog k x := by
  filter_upwards [(grows k).eventually (eventually_gt_atTop 0)] with x hx
  exact (Real.log_le_sub_one_of_pos hx).trans (sub_le_self _ zero_le_one)

theorem belowSecond (k : ℕ) : ∀ᶠ x in atTop, iterLog (k+2) x ≤ iterLog 2 x := by
  induction k with
  | zero => exact Eventually.of_forall fun _ => le_rfl
  | succ k ih =>
    filter_upwards [ih, decrease (k+2)] with x h h'
    exact h'.trans h

/-- Product of the intermediate factors in (D.2), with k = height - 1. -/
def middle : ℕ → ℝ → ℝ
  | 0 => fun _ => 1
  | k+1 => fun x => middle k x * iterLog (k+2) x ^ (3/2 : ℝ)

def bound (k : ℕ) (x : ℝ) :=
  x * Real.sqrt (iterLog 1 x) * (middle k x * iterLog (k+2) x ^ 2 * iterLog (k+3) x)

theorem middle_le (k : ℕ) :
    ∀ᶠ x in atTop, 0 ≤ middle k x ∧ middle k x ≤ (iterLog 2 x ^ 2) ^ k := by
  induction k with
  | zero => simp [middle]
  | succ k ih =>
    filter_upwards [ih, belowSecond k, (grows (k+2)).eventually_ge_atTop 1] with x h hle h1
    have h0 : 0 ≤ iterLog (k+2) x := zero_le_one.trans h1
    rw [middle, pow_succ]
    refine ⟨mul_nonneg h.1 (Real.rpow_nonneg h0 _), mul_le_mul h.2 ?_
      (Real.rpow_nonneg h0 _) (by positivity)⟩
    calc
      _ ≤ iterLog (k+2) x ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le h1 (by norm_num)
      _ = iterLog (k+2) x ^ 2 := by norm_cast
      _ ≤ _ := pow_le_pow_left₀ h0 hle _

/-- The explicit iterated-log bound, with any fixed multiplicative
constant, satisfies the exponent claimed in Theorems 1, 4 and 5. -/
theorem exponent (k : ℕ) (C ε : ℝ) (hc : 0 < C) (he : 0 < ε) :
    ∀ᶠ x in atTop, C * bound k x ≤ x * Real.log x ^ ((1/2 : ℝ) + ε) := by
  let d := 2*k + 3
  have ho := (isLittleO_log_rpow_rpow_atTop (d : ℝ) he).bound (inv_pos.mpr hc)
  filter_upwards [Real.tendsto_log_atTop.eventually ho, middle_le k, belowSecond k,
    belowSecond (k+1), (grows (k+2)).eventually_ge_atTop 0, (grows (k+3)).eventually_ge_atTop 0,
    Real.tendsto_log_atTop.eventually_ge_atTop 1, eventually_ge_atTop 1] with x h hm ha hb h2 h3 hx hx'
  have hx0 : 0 ≤ x := zero_le_one.trans hx'
  have hl : 0 ≤ Real.log x := zero_le_one.trans hx
  have hll : 0 ≤ Real.log (Real.log x) := Real.log_nonneg hx
  simp only [Real.norm_eq_abs, Real.rpow_natCast, abs_of_nonneg (pow_nonneg hll d),
    abs_of_nonneg (Real.rpow_nonneg hl ε)] at h
  have hu : middle k x * iterLog (k+2) x ^ 2 * iterLog (k+3) x ≤ iterLog 2 x ^ d := by
    calc
      _ ≤ ((iterLog 2 x ^ 2) ^ k * iterLog 2 x ^ 2) * iterLog 2 x :=
        mul_le_mul (mul_le_mul hm.2 (pow_le_pow_left₀ h2 ha _) (sq_nonneg _) (by positivity))
          hb h3 (by positivity)
      _ = _ := by rw [← pow_mul, ← pow_add, ← pow_succ]
  have hh : C * iterLog 2 x ^ d ≤ Real.log x ^ ε := (le_inv_mul_iff₀ hc).mp h
  have hf := (mul_le_mul_of_nonneg_left hu hc.le).trans hh
  rw [bound, Real.rpow_add (zero_lt_one.trans_le hx)]
  change C * (x * Real.sqrt (Real.log x) * _) ≤ _
  rw [Real.sqrt_eq_rpow]
  rw [← mul_assoc x, mul_left_comm C]
  exact mul_le_mul_of_nonneg_left hf (mul_nonneg hx0 (Real.rpow_nonneg hl (1/2 : ℝ)))

theorem borrowFits (Δ r c g : ℕ) (hr : 4*r ≤ Δ) (hc : c+2 ≤ 4*(Δ-1)) :
    (2+c)*r*g ≤ (Δ-1)*Δ*g := by
  apply Nat.mul_le_mul_right
  calc
    _ ≤ 4*(Δ-1)*r := Nat.mul_le_mul_right _ (by omega)
    _ = (Δ-1)*(4*r) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ hr

/-- Substitute the central gap in the two evaluation costs of (5.15). -/
theorem evaluationCost (g m L z D : ℝ) (hg : 0 ≤ g) (hz : 0 < z)
    (hw : m * L ^ 2 ≤ z ^ 2) (hd : z / 2 ≤ D) :
    g * m * L ^ 2 / D ≤ 2 * g * z := by
  apply (div_le_iff₀ (by linarith : 0 < D)).mpr
  calc
    _ = g * (m * L ^ 2) := by ring
    _ ≤ g * z ^ 2 := mul_le_mul_of_nonneg_left hw hg
    _ = 2 * g * z * (z/2) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hd (by positivity)

end
end QLDPCEncoding.TowerCost
