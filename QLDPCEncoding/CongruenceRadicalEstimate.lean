import QLDPCEncoding.CongruenceRadicalMass

/-!
# Uniform control of translations in the radical

Small displacement under the two unit translations puts little mass
outside the centered frequency square. The four normalizing shears
control the mass inside it, leaving a uniform bound for all translations
in the two-coordinate radical.
-/

namespace QLDPCEncoding.CongruenceSeed

open scoped Classical

noncomputable section

variable {m : ℕ} [NeZero m] {G : Type*} [Group G] [Fintype G]

/-- Control on the two unit translations and four normalizers bounds
every displacement along the radical, uniformly in its cyclic modulus. -/
theorem rightDisplacementSq_radical_le_of_shears (i : Multiplicative (ZMod m × ZMod m) →* G)
    (f : G → ℂ) (vertical horizontal : ℤ → G) (epsilon : ℝ) (he : 0 ≤ epsilon)
    (hf : (∑ g, ‖f g‖ ^ 2) ≤ 1)
    (hx : rightDisplacementSq f (i (Multiplicative.ofAdd (1, 0))) ≤ epsilon ^ 2)
    (hy : rightDisplacementSq f (i (Multiplicative.ofAdd (0, 1))) ≤ epsilon ^ 2)
    (hV : ∀ a : ℤ, a = 4 ∨ a = -4 → rightDisplacementSq f (vertical a) ≤ (2 * epsilon) ^ 2)
    (hH : ∀ a : ℤ, a = 4 ∨ a = -4 → rightDisplacementSq f (horizontal a) ≤ (2 * epsilon) ^ 2)
    (hActV : ∀ a : ℤ, a = 4 ∨ a = -4 → ∀ x,
      i (Multiplicative.ofAdd x) * vertical a = vertical a * i (Multiplicative.ofAdd (horizontalFrequencyShear (-a) x)))
    (hActH : ∀ a : ℤ, a = 4 ∨ a = -4 → ∀ x,
      i (Multiplicative.ofAdd x) * horizontal a = horizontal a * i (Multiplicative.ofAdd (verticalFrequencyShear (-a) x)))
    (u : ZMod m × ZMod m) :
    rightDisplacementSq f (i (Multiplicative.ofAdd u)) ≤
      16 * epsilon ^ 2 / outsidePhasePenalty + 64 * epsilon := by
  classical
  let K := ZMod m × ZMod m
  let mu := radicalFrequencyMass i f
  have hm : ∀ p : K, 0 ≤ mu p := radicalFrequencyMass_nonneg i f
  have hX : (∑ k : K, mu k * cyclicPhasePenalty k.1) ≤ epsilon ^ 2 := by
    rw [rightDisplacementSq_radical_eq] at hx
    simpa only [mu, cyclicPairDot, one_mul, zero_mul, add_zero] using hx
  have hY : (∑ k : K, mu k * cyclicPhasePenalty k.2) ≤ epsilon ^ 2 := by
    rw [rightDisplacementSq_radical_eq] at hy
    simpa only [mu, cyclicPairDot, one_mul, zero_mul, zero_add] using hy
  have hVert (a : ℤ) (ha : a = 4 ∨ a = -4) (S : Finset K) :
      (∑ k ∈ S, mu k) ≤ (∑ k ∈ S.image (verticalFrequencyShear a), mu k) + 4 * epsilon := by
    have hDual (k x : K) : cyclicPairDot (horizontalFrequencyShear (-a) x) (verticalFrequencyShear a k) = cyclicPairDot x k := by
      simpa only [neg_neg] using cyclicPairDot_horizontal_dual (-a) x k
    have h := radicalFrequencyMass_le_image_add i f (vertical a) (horizontalFrequencyShear (-a))
      (verticalFrequencyShear a) (hActV a ha) hDual S (2 * epsilon) (by positivity) hf (hV a ha)
    simpa only [mu, ← mul_assoc, show (2 : ℝ) * 2 = 4 by norm_num] using h
  have hHor (a : ℤ) (ha : a = 4 ∨ a = -4) (S : Finset K) :
      (∑ k ∈ S, mu k) ≤ (∑ k ∈ S.image (horizontalFrequencyShear a), mu k) + 4 * epsilon := by
    have hDual (k x : K) : cyclicPairDot (verticalFrequencyShear (-a) x) (horizontalFrequencyShear a k) = cyclicPairDot x k := by
      simpa only [neg_neg] using cyclicPairDot_vertical_dual (-a) x k
    have h := radicalFrequencyMass_le_image_add i f (horizontal a) (verticalFrequencyShear (-a))
      (horizontalFrequencyShear a) (hActH a ha) hDual S (2 * epsilon) (by positivity) hf (hH a ha)
    simpa only [mu, ← mul_assoc, show (2 : ℝ) * 2 = 4 by norm_num] using h
  let far := (Finset.univ : Finset K).filter (fun p => ¬ NearZeroFrequency p)
  let nonzero := (Finset.univ : Finset K).filter (fun p => p ≠ (0, 0))
  have hFar : (∑ k ∈ far, mu k) ≤ 2 * epsilon ^ 2 / outsidePhasePenalty := by
    apply (le_div_iff₀ outsidePhasePenalty_pos).mpr
    rw [mul_comm]
    have h := outsideFrequencyMass_mul_le_phase_energy mu hm
    change outsidePhasePenalty * (∑ k ∈ far, mu k) ≤ _ at h
    simp only [mul_add, Finset.sum_add_distrib] at h
    linarith only [h, hX, hY]
  have hOutside := nontrivialFrequencyMass_le_of_shear_errors mu hm (4 * epsilon) hVert hHor
  change (∑ k ∈ nonzero, mu k) ≤ 2 * (∑ k ∈ far, mu k) + 4 * (4 * epsilon) at hOutside
  have hNormPhase (k : ZMod m) : cyclicPhasePenalty k ≤ 4 := by
    have h := norm_sub_le (ZMod.stdAddChar k) (1 : ℂ)
    rw [cyclicCharacter_norm, norm_one, show (1 : ℝ) + 1 = 2 by norm_num] at h
    exact (pow_le_pow_left₀ (norm_nonneg _) h 2).trans_eq (by norm_num)
  have hRemoveZero : (∑ k ∈ nonzero, mu k * cyclicPhasePenalty (cyclicPairDot u k)) =
      ∑ k : K, mu k * cyclicPhasePenalty (cyclicPairDot u k) := by
    refine Finset.sum_subset (Finset.subset_univ _) (fun k _ hk => ?_)
    have hk0 : k = (0, 0) := by
      by_contra hn
      exact hk (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hn⟩)
    rw [hk0]
    simp [cyclicPairDot, cyclicPhasePenalty, AddChar.map_zero_eq_one]
  rw [rightDisplacementSq_radical_eq]
  change (∑ k : K, mu k * cyclicPhasePenalty (cyclicPairDot u k)) ≤ _
  rw [← hRemoveZero]
  calc
    _ ≤ ∑ k ∈ nonzero, 4 * mu k := by
      apply Finset.sum_le_sum
      intro k _
      rw [mul_comm 4]
      exact mul_le_mul_of_nonneg_left (hNormPhase _) (hm k)
    _ = 4 * ∑ k ∈ nonzero, mu k := (Finset.mul_sum _ _ _).symm
    _ ≤ 4 * (2 * (∑ k ∈ far, mu k) + 4 * (4 * epsilon)) :=
      mul_le_mul_of_nonneg_left hOutside (by norm_num)
    _ ≤ 4 * (2 * (2 * epsilon ^ 2 / outsidePhasePenalty) + 4 * (4 * epsilon)) :=
      mul_le_mul_of_nonneg_left
        (add_le_add_left (mul_le_mul_of_nonneg_left hFar (by norm_num : (0 : ℝ) ≤ 2)) (4 * (4 * epsilon)))
        (by norm_num)
    _ = _ := by ring

end

end QLDPCEncoding.CongruenceSeed
