import QLDPCEncoding.PauliExitExponent

/-!
# Uniform radius and inverse-temperature scales for storage
-/

namespace QLDPCEncoding

open Filter

noncomputable section

/-- Eventually the floor radius is positive, within the soundness
range, and has twice its correction radius below the distance bound. -/
theorem pauliFloorRadius_eventually {a α δ : ℝ} (ha : 0 < a) (ha₁ : a < 1) (hα : a < α) (hδ : a < δ / 2) :
    ∀ᶠ n : ℕ in atTop,
      let r := ⌊a * (n : ℝ)⌋₊
      0 < r ∧ r ≤ n ∧ (r : ℝ) ≤ α * n ∧ (2 * (r - 1) : ℕ) < δ * (n : ℝ) := by
  filter_upwards [eventually_ge_atTop (⌈a⁻¹⌉₊ : ℕ), eventually_gt_atTop (0 : ℕ)] with n hn hn₀
  let r := ⌊a * (n : ℝ)⌋₊
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn₀
  have ht : a⁻¹ ≤ (n : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hn)
  have hOne : 1 ≤ a * (n : ℝ) := by
    rw [← one_div] at ht
    simpa only [mul_comm (n : ℝ)] using (div_le_iff₀ ha).mp ht
  have hr : (r : ℝ) ≤ a * n := Nat.floor_le (by positivity)
  have hr₀ : 0 < r := Nat.le_floor (by exact_mod_cast hOne : ((1 : ℕ) : ℝ) ≤ a * n)
  have hrn : r ≤ n := by
    exact_mod_cast hr.trans (mul_le_of_le_one_left hn'.le ha₁.le)
  have hrα := hr.trans (mul_le_mul_of_nonneg_right hα.le hn'.le)
  have hrd : (2 * (r - 1) : ℕ) < δ * (n : ℝ) := calc
    _ ≤ (2 : ℝ) * r := by exact_mod_cast Nat.mul_le_mul_left 2 (Nat.sub_le r 1)
    _ ≤ 2 * (a * (n : ℝ)) := mul_le_mul_of_nonneg_left hr (by norm_num)
    _ = (2 * a) * n := by ring
    _ < _ := mul_lt_mul_of_pos_right (by linarith only [hδ]) hn'
  exact ⟨hr₀, hrn, hrα, hrd⟩

theorem pauliExitCoefficient_antitone (n r : ℕ) (Γ κ : ℝ) (hΓ : 0 ≤ Γ) (hκ : 0 ≤ κ) :
    Antitone (fun β => pauliExitCoefficient n r Γ β κ) := by
  intro x y hxy
  unfold pauliExitCoefficient
  apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
  have h := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hxy hκ) (Nat.cast_nonneg r)
  linarith only [h]

/-- One fixed temperature threshold can accommodate both the storage
entropy inequality and a prescribed preparation threshold. -/
theorem exists_uniform_pauliWindow_temperature (Γ κ a βprep : ℝ)
    (hΓ : 0 ≤ Γ) (hκ : 0 < κ) (ha : 0 < a) (ha₁ : a < 1) :
    ∃ β₀ c : ℝ, 0 ≤ β₀ ∧ βprep ≤ β₀ ∧ 0 < c ∧
      ∀ᶠ n : ℕ in atTop, ∀ β ≥ β₀,
        pauliExitCoefficient n ⌊a * (n : ℝ)⌋₊ Γ β κ ≤ Real.exp (-c * (n : ℝ)) := by
  let entropy := Real.binEntropy a + a * Real.log 3
  let β₀ := max 0 (max βprep ((entropy + 1) / (κ * a)))
  have hPos : 0 < κ * a := mul_pos hκ ha
  have hβ : (entropy + 1) / (κ * a) ≤ β₀ := (le_max_right _ _).trans (le_max_right _ _)
  have hEntropy : entropy < β₀ * κ * a := by
    rw [mul_assoc]
    exact (lt_add_one entropy).trans_le ((div_le_iff₀ hPos).mp hβ)
  obtain ⟨c, hc, h⟩ := pauliExitCoefficient_eventually_exp_small Γ β₀ κ a hΓ ha ha₁ hEntropy
  refine ⟨β₀, c, le_max_left _ _, (le_max_left _ _).trans (le_max_right _ _), hc, ?_⟩
  filter_upwards [h] with n hn β hβ'
  exact (pauliExitCoefficient_antitone n _ Γ κ hΓ hκ.le hβ').trans hn

end

end QLDPCEncoding
