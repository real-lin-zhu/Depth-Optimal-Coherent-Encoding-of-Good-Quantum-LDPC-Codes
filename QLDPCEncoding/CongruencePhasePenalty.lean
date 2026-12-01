import QLDPCEncoding.CongruenceShearMass
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar

/-!
# Translation penalty outside the small frequency square

The primitive cyclic character at a centered frequency outside the
interval of relative radius `1/16` has distance from one bounded
below independently of the modulus.
-/

namespace QLDPCEncoding.CongruenceSeed

open scoped Classical

noncomputable section

variable {m : ℕ} [NeZero m]

/-- The squared displacement of the primitive character at one frequency. -/
def cyclicPhasePenalty (k : ZMod m) : ℝ := ‖ZMod.stdAddChar k - 1‖ ^ 2

/-- A modulus-independent translation penalty for the complement of
the small interval. -/
def outsidePhasePenalty : ℝ := (2 * Real.sin (Real.pi / 16)) ^ 2

theorem outsidePhasePenalty_pos : 0 < outsidePhasePenalty := by
  have hsin : 0 < Real.sin (Real.pi / 16) :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith only [Real.pi_pos])
  unfold outsidePhasePenalty
  positivity

private theorem abs_sin_centered {x : ℝ} (hx : |x| ≤ Real.pi / 2) : |Real.sin x| = Real.sin |x| := by
  by_cases hx0 : 0 ≤ x
  · rw [abs_of_nonneg hx0] at hx ⊢
    exact abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi hx0 (by linarith only [hx, Real.pi_pos]))
  · have hxneg := lt_of_not_ge hx0
    rw [abs_of_neg hxneg] at hx ⊢
    have hp := Real.sin_nonneg_of_nonneg_of_le_pi (by linarith only [hxneg] : 0 ≤ -x)
      (by linarith only [hx, Real.pi_pos])
    rw [← abs_of_nonneg hp, Real.sin_neg, abs_neg]

theorem outsidePhasePenalty_le_cyclicPenalty (k : ZMod m) (hk : (m : ℤ) < 16 * |k.valMinAbs|) :
    outsidePhasePenalty ≤ cyclicPhasePenalty k := by
  let t : ℝ := Real.pi * (k.valMinAbs : ℝ) / (m : ℝ)
  have hm : (0 : ℝ) < m := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne m)
  have hb := k.valMinAbs_mem_Ioc
  have hUpper : (k.valMinAbs : ℝ) * 2 ≤ (m : ℝ) := by exact_mod_cast hb.2
  have hLower : -(m : ℝ) < (k.valMinAbs : ℝ) * 2 := by exact_mod_cast hb.1
  have habsUpper : |(k.valMinAbs : ℝ)| ≤ (m : ℝ) / 2 :=
    abs_le.mpr ⟨by linarith only [hLower], by linarith only [hUpper]⟩
  have hfar : (m : ℝ) < 16 * |(k.valMinAbs : ℝ)| := by exact_mod_cast hk
  have habsLower : (m : ℝ) / 16 ≤ |(k.valMinAbs : ℝ)| := by linarith only [hfar]
  have ht : |t| = Real.pi * |(k.valMinAbs : ℝ)| / (m : ℝ) := by
    simp only [t, abs_div, abs_mul, abs_of_nonneg Real.pi_pos.le, abs_of_nonneg hm.le]
  have htUpper : |t| ≤ Real.pi / 2 := by
    rw [ht]
    apply (div_le_iff₀ hm).mpr
    have h := mul_le_mul_of_nonneg_left habsUpper Real.pi_pos.le
    linarith only [h]
  have htLower : Real.pi / 16 ≤ |t| := by
    rw [ht]
    apply (le_div_iff₀ hm).mpr
    have h := mul_le_mul_of_nonneg_left habsLower Real.pi_pos.le
    linarith only [h]
  have hsin : Real.sin (Real.pi / 16) ≤ Real.sin |t| := by
    apply Real.strictMonoOn_sin.monotoneOn
    · exact ⟨by linarith only [Real.pi_pos], by linarith only [Real.pi_pos]⟩
    · exact ⟨(by linarith only [Real.pi_pos] : -(Real.pi / 2) ≤ 0).trans (abs_nonneg _), htUpper⟩
    · exact htLower
  have hc : ZMod.stdAddChar k = Complex.exp (Complex.I * (2 * t : ℝ)) := by
    have hk' := ZMod.stdAddChar_coe (N := m) k.valMinAbs
    rw [ZMod.coe_valMinAbs] at hk'
    rw [hk']
    apply congrArg Complex.exp
    simp only [t, Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_ofNat, Complex.ofReal_natCast,
      Complex.ofReal_intCast]
    ring
  have hnorm : ‖ZMod.stdAddChar k - 1‖ = 2 * Real.sin |t| := by
    rw [hc, Complex.norm_exp_I_mul_ofReal_sub_one, show 2 * t / 2 = t by ring, Real.norm_eq_abs, abs_mul,
      abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), abs_sin_centered htUpper]
  rw [cyclicPhasePenalty, hnorm, outsidePhasePenalty]
  apply pow_le_pow_left₀
  · have hs := Real.sin_nonneg_of_nonneg_of_le_pi (by positivity : 0 ≤ Real.pi / 16) (by linarith only [Real.pi_pos])
    positivity
  · exact mul_le_mul_of_nonneg_left hsin (by norm_num)

/-- Each frequency outside the square pays the uniform penalty in
at least one of the two translation energy sums. -/
theorem outsideFrequencyMass_mul_le_phase_energy (mu : ZMod m × ZMod m → ℝ) (hmu : ∀ p, 0 ≤ mu p) :
    outsidePhasePenalty * (∑ p ∈ Finset.univ.filter (fun p : ZMod m × ZMod m => ¬ NearZeroFrequency p), mu p) ≤
      ∑ p, mu p * (cyclicPhasePenalty p.1 + cyclicPhasePenalty p.2) := by
  classical
  let outside := (Finset.univ : Finset (ZMod m × ZMod m)).filter (fun p => ¬ NearZeroFrequency p)
  change outsidePhasePenalty * (∑ p ∈ outside, mu p) ≤ _
  rw [Finset.mul_sum]
  calc
    _ ≤ ∑ p ∈ outside, mu p * (cyclicPhasePenalty p.1 + cyclicPhasePenalty p.2) := by
      apply Finset.sum_le_sum
      intro p hp
      rw [mul_comm outsidePhasePenalty]
      apply mul_le_mul_of_nonneg_left _ (hmu p)
      have hfar : ¬ NearZeroFrequency p := (Finset.mem_filter.mp hp).2
      by_cases hx : (16 : ℤ) * |p.1.valMinAbs| ≤ (m : ℤ)
      · have hy : (m : ℤ) < 16 * |p.2.valMinAbs| := lt_of_not_ge fun hy => hfar ⟨hx, hy⟩
        exact (outsidePhasePenalty_le_cyclicPenalty p.2 hy).trans (le_add_of_nonneg_left (sq_nonneg _))
      · exact (outsidePhasePenalty_le_cyclicPenalty p.1 (lt_of_not_ge hx)).trans
          (le_add_of_nonneg_right (sq_nonneg _))
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun p _ _ => by
      unfold cyclicPhasePenalty
      exact mul_nonneg (hmu p) (add_nonneg (sq_nonneg _) (sq_nonneg _)))

end

end QLDPCEncoding.CongruenceSeed
