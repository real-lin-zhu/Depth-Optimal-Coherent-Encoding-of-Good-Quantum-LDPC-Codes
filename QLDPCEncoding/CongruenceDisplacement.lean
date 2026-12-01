import QLDPCEncoding.CongruenceRadicalMass
import QLDPCEncoding.WalkMixing

/-!
# Squared displacement in the regular action

Bounded products of controlled translations have controlled
displacement. The sum over all translations of a mean-zero function
and the sum over a generating list give the two Rayleigh comparisons.
-/

namespace QLDPCEncoding.CongruenceSeed

noncomputable section

variable {G : Type*} [Group G] [Fintype G]

theorem rightDisplacementSq_nonneg (f : G → ℂ) (s : G) : 0 ≤ rightDisplacementSq f s :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

/-- Reversing a translation gives the same squared displacement. -/
theorem rightDisplacementSq_inv (f : G → ℂ) (s : G) : rightDisplacementSq f s⁻¹ = rightDisplacementSq f s := by
  have h := Equiv.sum_comp (Equiv.mulRight s) (fun g => ‖f (g * s⁻¹) - f g‖ ^ 2)
  change (∑ g : G, ‖f (g * s * s⁻¹) - f (g * s)‖ ^ 2) = rightDisplacementSq f s⁻¹ at h
  simp only [mul_inv_cancel_right] at h
  refine h.symm.trans ?_
  unfold rightDisplacementSq
  exact Finset.sum_congr rfl fun g _ => congrArg (· ^ 2) (norm_sub_rev (f g) (f (g * s)))

/-- The two-factor squared displacement inequality. -/
theorem rightDisplacementSq_mul_le (f : G → ℂ) (s t : G) :
    rightDisplacementSq f (s * t) ≤ 2 * (rightDisplacementSq f s + rightDisplacementSq f t) := by
  have hReindex : (∑ g : G, ‖f ((g * s) * t) - f (g * s)‖ ^ 2) = rightDisplacementSq f t :=
    Equiv.sum_comp (Equiv.mulRight s) (fun g => ‖f (g * t) - f g‖ ^ 2)
  calc
    _ ≤ ∑ g : G, 2 * (‖f (g * s) - f g‖ ^ 2 + ‖f ((g * s) * t) - f (g * s)‖ ^ 2) := by
      apply Finset.sum_le_sum
      intro g _
      change ‖f (g * (s * t)) - f g‖ ^ 2 ≤ _
      rw [← mul_assoc]
      have h : f ((g * s) * t) - f g = (f ((g * s) * t) - f (g * s)) + (f (g * s) - f g) := by abel
      rw [h]
      have ht := norm_add_le (f ((g * s) * t) - f (g * s)) (f (g * s) - f g)
      have hs := pow_le_pow_left₀ (norm_nonneg _) ht 2
      have hneg := sq_nonneg (‖f ((g * s) * t) - f (g * s)‖ - ‖f (g * s) - f g‖)
      nlinarith only [hs, hneg]
    _ = _ := by
      rw [← Finset.mul_sum, Finset.sum_add_distrib, hReindex]
      rfl

/-- A length bound on a product of controlled translations gives a
uniform squared displacement estimate, independent of the group size. -/
theorem rightDisplacementSq_list_prod_le (f : G → ℂ) (s : List G) {d : ℝ} (hd : 0 ≤ d)
    (hs : ∀ x ∈ s, rightDisplacementSq f x ≤ d) : rightDisplacementSq f s.prod ≤ (4 : ℝ) ^ s.length * d := by
  induction s with
  | nil => simp [rightDisplacementSq, hd]
  | cons x s ih =>
    have hx := hs x (by simp)
    have ht := ih (fun g hg => hs g (List.mem_cons.mpr (.inr hg)))
    have h4 : (1 : ℝ) ≤ (4 : ℝ) ^ s.length := by
      simpa only [pow_zero] using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 4) (Nat.zero_le s.length)
    have hD : d ≤ (4 : ℝ) ^ s.length * d := by simpa only [one_mul] using mul_le_mul_of_nonneg_right h4 hd
    change rightDisplacementSq f (x * s.prod) ≤ (4 : ℝ) ^ (s.length + 1) * d
    calc
      _ ≤ 2 * (rightDisplacementSq f x + rightDisplacementSq f s.prod) := rightDisplacementSq_mul_le f x s.prod
      _ ≤ 2 * (d + (4 : ℝ) ^ s.length * d) := mul_le_mul_of_nonneg_left (add_le_add hx ht) (by norm_num)
      _ ≤ _ := by rw [pow_succ]; linarith only [hD]

private theorem rightDisplacementSq_ofReal_eq (f : G → ℝ) (s : G) :
    rightDisplacementSq (fun g => (f g : ℂ)) s = 2 * sumSquares f - 2 * ∑ g, f g * f (g * s) := by
  have h : (∑ g : G, f (g * s) ^ 2) = sumSquares f := Equiv.sum_comp (Equiv.mulRight s) (fun g => f g ^ 2)
  unfold rightDisplacementSq
  simp only [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, sq_abs, sub_sq,
    Finset.sum_sub_distrib, Finset.sum_add_distrib]
  simp only [h, show (∑ g : G, f g ^ 2) = sumSquares f from rfl]
  have hprod : (∑ g : G, 2 * f (g * s) * f g) = 2 * ∑ g : G, f g * f (g * s) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun g _ => by ring)
  rw [hprod]
  ring

/-- Averaging the squared displacement of a mean-zero function over
every right translation gives twice its squared norm. -/
theorem sum_rightDisplacementSq_ofReal (f : G → ℝ) (hf : ∑ g, f g = 0) :
    (∑ s : G, rightDisplacementSq (fun g => (f g : ℂ)) s) = 2 * Fintype.card G * sumSquares f := by
  simp only [rightDisplacementSq_ofReal_eq, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    ← Finset.mul_sum]
  have h : (∑ s : G, ∑ g : G, f g * f (g * s)) = 0 := by
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum]
    have hAt (g : G) : (∑ s : G, f (g * s)) = 0 :=
      (Equiv.sum_comp (Equiv.mulLeft g) f).trans hf
    simp only [hAt, mul_zero, Finset.sum_const_zero]
  rw [h]
  ring

variable {I : Type*} [Fintype I] [Nonempty I]

/-- A lower bound on the total generator displacement is the
corresponding upper bound on the walk's Rayleigh quotient. -/
theorem cayleyRayleigh_le_of_displacement (s : I → G) (f : G → ℝ) {eta : ℝ}
    (h : eta * sumSquares f ≤ ∑ i, rightDisplacementSq (fun g => (f g : ℂ)) (s i)) :
    (∑ g, f g * walkAverage (fun i => Equiv.mulRight (s i)) f g) ≤
      (1 - eta / (2 * Fintype.card I)) * sumSquares f := by
  have hI : (0 : ℝ) < Fintype.card I := by exact_mod_cast Fintype.card_pos
  let q := ∑ i : I, ∑ g : G, f g * f (g * s i)
  have hD : eta * sumSquares f ≤ 2 * Fintype.card I * sumSquares f - 2 * q := by
    simpa only [rightDisplacementSq_ofReal_eq, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, ← Finset.mul_sum, mul_left_comm (Fintype.card I : ℝ) 2, mul_assoc, q] using h
  have hPair : (∑ g, f g * walkAverage (fun i => Equiv.mulRight (s i)) f g) = q / Fintype.card I := by
    simp only [walkAverage, ← mul_div_assoc, Finset.mul_sum, ← Finset.sum_div, q]
    rw [Finset.sum_comm]
    rfl
  rw [hPair]
  apply (div_le_iff₀ hI).mpr
  have hc : ((1 - eta / (2 * Fintype.card I)) * sumSquares f) * Fintype.card I =
      (Fintype.card I : ℝ) * sumSquares f - eta * sumSquares f / 2 := by
    field_simp [hI.ne']
  rw [hc]
  linarith only [hD]

end

end QLDPCEncoding.CongruenceSeed
