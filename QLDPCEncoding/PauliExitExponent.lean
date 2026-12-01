import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
import Mathlib.Data.Nat.Choose.Sum

/-!
# Entropic estimate for the Pauli exit coefficient

A single term in the binomial expansion gives the entropy bound on a
fixed-weight shell. The three nonidentity Paulis contribute `r log 3`.
-/

namespace QLDPCEncoding

open Filter
open scoped Topology

noncomputable section

theorem choose_le_exp_binaryEntropy {n r : ℕ} (hr : r ≤ n) :
    (n.choose r : ℝ) ≤ Real.exp ((n : ℝ) * Real.binEntropy ((r : ℝ) / n)) := by
  by_cases hz : r = 0
  · subst r
    simp
  by_cases ht : r = n
  · subst r
    have hn : (n : ℝ) ≠ 0 := by exact_mod_cast hz
    simp [hn]
  let p : ℝ := (r : ℝ) / n
  have hn : 0 < (n : ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero (by omega : n ≠ 0))
  have hp : 0 < p := div_pos (by exact_mod_cast Nat.pos_of_ne_zero hz) hn
  have hp1 : p < 1 := (div_lt_one hn).mpr (by exact_mod_cast lt_of_le_of_ne hr ht)
  have hq : 0 < 1 - p := sub_pos.mpr hp1
  have hsum : (∑ k ∈ Finset.range (n + 1), p ^ k * (1 - p) ^ (n - k) * (n.choose k : ℝ)) = 1 := by
    rw [← add_pow, show p + (1 - p) = 1 by ring, one_pow]
  have hterm : p ^ r * (1 - p) ^ (n - r) * (n.choose r : ℝ) ≤ 1 := by
    calc
      _ ≤ ∑ k ∈ Finset.range (n + 1), p ^ k * (1 - p) ^ (n - k) * (n.choose k : ℝ) :=
        Finset.single_le_sum (fun _ _ => by positivity) (Finset.mem_range.mpr (Nat.lt_succ_of_le hr))
      _ = 1 := hsum
  have hpr : (n : ℝ) * p = r := by unfold p; field_simp
  have hqr : (n : ℝ) * (1 - p) = ((n - r : ℕ) : ℝ) := by
    rw [Nat.cast_sub hr]
    calc
      _ = (n : ℝ) - (n : ℝ) * p := by ring
      _ = _ := by rw [hpr]
  have hexp : p ^ r * (1 - p) ^ (n - r) = Real.exp (-((n : ℝ) * Real.binEntropy p)) := by
    calc
      _ = Real.exp ((r : ℝ) * Real.log p + ((n - r : ℕ) : ℝ) * Real.log (1 - p)) := by
        rw [Real.exp_add, Real.exp_nat_mul, Real.exp_nat_mul, Real.exp_log hp, Real.exp_log hq]
      _ = _ := by
        congr 1
        rw [← hpr, ← hqr, Real.binEntropy, Real.log_inv, Real.log_inv]
        ring
  have h : (n.choose r : ℝ) ≤ 1 / Real.exp (-((n : ℝ) * Real.binEntropy p)) := by
    apply (le_div_iff₀ (Real.exp_pos _)).mpr
    rw [← hexp, mul_comm]
    exact hterm
  simpa only [one_div, Real.exp_neg, inv_inv] using h

def pauliExitCoefficient (n r : ℕ) (Γ β κ : ℝ) : ℝ :=
  3 * n * Γ * ((3 : ℝ) ^ r * (n.choose r : ℝ)) * Real.exp (-β * κ * r)

def pauliExitExponent (β κ p : ℝ) : ℝ := Real.binEntropy p + p * Real.log 3 - β * κ * p

theorem pauliExitCoefficient_le_entropy {n r : ℕ} (hn : 0 < n) (hr : r ≤ n)
    (Γ β κ : ℝ) (hΓ : 0 ≤ Γ) :
    pauliExitCoefficient n r Γ β κ ≤ 3 * n * Γ * Real.exp ((n : ℝ) * pauliExitExponent β κ ((r : ℝ) / n)) := by
  let p : ℝ := (r : ℝ) / n
  have hpr : (n : ℝ) * p = r := by
    have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
    unfold p
    field_simp
  have hbase : (3 : ℝ) ^ r = Real.exp ((r : ℝ) * Real.log 3) := by
    rw [Real.exp_nat_mul, Real.exp_log (by norm_num : (0 : ℝ) < 3)]
  calc
    _ ≤ 3 * n * Γ * ((3 : ℝ) ^ r * Real.exp ((n : ℝ) * Real.binEntropy p)) * Real.exp (-β * κ * r) := by
      apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact mul_le_mul_of_nonneg_left (choose_le_exp_binaryEntropy hr) (by positivity)
    _ = _ := by
      rw [hbase, ← Real.exp_add, mul_assoc (3 * (n : ℝ) * Γ), ← Real.exp_add]
      congr 2
      change _ = (n : ℝ) * pauliExitExponent β κ p
      rw [pauliExitExponent, ← hpr]
      ring

private theorem tendsto_scaled_floor_ratio (a : ℝ) (ha : 0 ≤ a) :
    Tendsto (fun n : ℕ => (⌊a * (n : ℝ)⌋₊ : ℝ) / (n : ℝ)) atTop (𝓝 a) := by
  refine tendsto_order.2 ⟨?_, ?_⟩
  · intro b hb
    have hpos : 0 < a - b := sub_pos.mpr hb
    filter_upwards [eventually_gt_atTop (⌈(a - b)⁻¹⌉₊ : ℕ)] with n hn
    have hN : (a - b)⁻¹ < (n : ℝ) := (Nat.le_ceil _).trans_lt (by exact_mod_cast hn)
    have hposn : 0 < (n : ℝ) := (inv_pos.mpr hpos).trans hN
    have hmul : 1 < (a - b) * (n : ℝ) := by
      rw [← one_div] at hN
      simpa only [mul_comm (n : ℝ)] using (div_lt_iff₀ hpos).mp hN
    have hf := Nat.lt_floor_add_one (a * (n : ℝ))
    apply (lt_div_iff₀ hposn).mpr
    linarith only [hmul, hf]
  · intro b hb
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    have hposn : 0 < (n : ℝ) := by exact_mod_cast hn
    apply (div_lt_iff₀ hposn).mpr
    exact (Nat.floor_le (mul_nonneg ha hposn.le)).trans_lt (mul_lt_mul_of_pos_right hb hposn)

/-- The stated entropy condition absorbs the polynomial jump-rate
prefactor and gives an exponential bound at the floor radius. -/
theorem pauliExitCoefficient_eventually_exp_small (Γ β κ a : ℝ) (hΓ : 0 ≤ Γ) (ha : 0 < a) (ha' : a < 1)
    (hβ : Real.binEntropy a + a * Real.log 3 < β * κ * a) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop,
      pauliExitCoefficient n ⌊a * (n : ℝ)⌋₊ Γ β κ ≤ Real.exp (-c * (n : ℝ)) := by
  let c := -pauliExitExponent β κ a / 4
  have hneg : pauliExitExponent β κ a < 0 := sub_neg.mpr hβ
  have hc : 0 < c := div_pos (neg_pos.mpr hneg) (by norm_num)
  have hcont : Continuous (pauliExitExponent β κ) := by
    unfold pauliExitExponent
    fun_prop
  have ht := (hcont.continuousAt (x := a)).tendsto.comp (tendsto_scaled_floor_ratio a ha.le)
  have hnear : ∀ᶠ n : ℕ in atTop,
      pauliExitExponent β κ ((⌊a * (n : ℝ)⌋₊ : ℝ) / (n : ℝ)) < -2 * c :=
    (tendsto_order.1 ht).2 _ (by unfold c; linarith only [hneg])
  refine ⟨c, hc, ?_⟩
  filter_upwards [hnear, eventually_gt_atTop (0 : ℕ), eventually_ge_atTop (⌈12 * Γ / c ^ 2⌉₊ : ℕ)] with n he hn hlarge
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have hr : ⌊a * (n : ℝ)⌋₊ ≤ n := by
    have h := (Nat.floor_le (mul_nonneg ha.le hn'.le)).trans (mul_le_of_le_one_left hn'.le ha'.le)
    exact_mod_cast h
  have hlarge' : 12 * Γ / c ^ 2 ≤ (n : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hlarge)
  have h12 : 12 * Γ ≤ (n : ℝ) * c ^ 2 := (div_le_iff₀ (pow_pos hc _)).mp hlarge'
  have hpolynomial : 3 * (n : ℝ) * Γ ≤ Real.exp (c * (n : ℝ)) := by
    calc
      _ ≤ (c * (n : ℝ) / 2) ^ 2 := by
        have h := mul_le_mul_of_nonneg_right h12 hn'.le
        nlinarith only [h]
      _ ≤ Real.exp (c * (n : ℝ) / 2) ^ 2 := by
        apply pow_le_pow_left₀ (by positivity)
        exact (by linarith : c * (n : ℝ) / 2 ≤ c * (n : ℝ) / 2 + 1).trans (Real.add_one_le_exp _)
      _ = _ := by rw [pow_two, ← Real.exp_add]; congr 1; ring
  calc
    _ ≤ 3 * (n : ℝ) * Γ * Real.exp ((n : ℝ) *
        pauliExitExponent β κ ((⌊a * (n : ℝ)⌋₊ : ℝ) / (n : ℝ))) := pauliExitCoefficient_le_entropy hn hr Γ β κ hΓ
    _ ≤ 3 * (n : ℝ) * Γ * Real.exp ((n : ℝ) * (-2 * c)) := by
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left he.le hn'.le)) (by positivity)
    _ ≤ Real.exp (c * (n : ℝ)) * Real.exp ((n : ℝ) * (-2 * c)) :=
      mul_le_mul_of_nonneg_right hpolynomial (Real.exp_pos _).le
    _ = _ := by rw [← Real.exp_add]; congr 1; ring

theorem pauliExitCoefficient_exponential_time_window (n r : ℕ) (Γ β κ c t : ℝ) (ht : 0 ≤ t)
    (hc : pauliExitCoefficient n r Γ β κ ≤ Real.exp (-c * (n : ℝ)))
    (htime : t ≤ Real.exp (c * (n : ℝ)) / 8) : t * pauliExitCoefficient n r Γ β κ ≤ 1 / 8 := by
  calc
    _ ≤ t * Real.exp (-c * (n : ℝ)) := mul_le_mul_of_nonneg_left hc ht
    _ ≤ (Real.exp (c * (n : ℝ)) / 8) * Real.exp (-c * (n : ℝ)) := mul_le_mul_of_nonneg_right htime (Real.exp_pos _).le
    _ = _ := by
      rw [div_mul_eq_mul_div, ← Real.exp_add, show c * (n : ℝ) + -c * (n : ℝ) = 0 by ring, Real.exp_zero]

end

end QLDPCEncoding
