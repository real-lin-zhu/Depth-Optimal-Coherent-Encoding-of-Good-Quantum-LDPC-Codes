import QLDPCEncoding.CongruencePhasePenalty
import QLDPCEncoding.CongruenceRadicalFourier

/-!
# Frequency mass under translations and conjugation

The squared difference of two functions bounds the change of mass on
any frequency subset. A normalizing element thus gives approximate
invariance under its induced permutation of the radical frequencies.
-/

namespace QLDPCEncoding.CongruenceSeed

open scoped Classical

noncomputable section

private theorem squared_mass_le_of_displacement {X : Type*} [Fintype X] (S : Finset X)
    (f h : X → ℂ) (epsilon : ℝ) (he : 0 ≤ epsilon)
    (hf : (∑ x, ‖f x‖ ^ 2) ≤ 1) (hh : (∑ x, ‖h x‖ ^ 2) ≤ 1)
    (hd : (∑ x, ‖f x - h x‖ ^ 2) ≤ epsilon ^ 2) :
    (∑ x ∈ S, ‖f x‖ ^ 2) ≤ (∑ x ∈ S, ‖h x‖ ^ 2) + 2 * epsilon := by
  let a (x : X) := ‖f x - h x‖
  let b (x : X) := ‖f x‖ + ‖h x‖
  have hA : (∑ x ∈ S, a x ^ 2) ≤ epsilon ^ 2 :=
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun x _ _ => sq_nonneg (a x)).trans hd
  have hF : (∑ x ∈ S, ‖f x‖ ^ 2) ≤ 1 :=
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun x _ _ => sq_nonneg ‖f x‖).trans hf
  have hH : (∑ x ∈ S, ‖h x‖ ^ 2) ≤ 1 :=
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun x _ _ => sq_nonneg ‖h x‖).trans hh
  have hB : (∑ x ∈ S, b x ^ 2) ≤ 4 := by
    calc
      _ ≤ ∑ x ∈ S, 2 * (‖f x‖ ^ 2 + ‖h x‖ ^ 2) := by
        apply Finset.sum_le_sum
        intro x _
        change (‖f x‖ + ‖h x‖) ^ 2 ≤ _
        nlinarith only [sq_nonneg (‖f x‖ - ‖h x‖)]
      _ = 2 * ((∑ x ∈ S, ‖f x‖ ^ 2) + ∑ x ∈ S, ‖h x‖ ^ 2) := by
        rw [← Finset.mul_sum, Finset.sum_add_distrib]
      _ ≤ _ := by linarith only [hF, hH]
  have hprod : (∑ x ∈ S, a x * b x) ≤ 2 * epsilon := by
    apply (sq_le_sq₀ (Finset.sum_nonneg fun x _ => mul_nonneg (norm_nonneg _) (add_nonneg (norm_nonneg _) (norm_nonneg _)))
      (by positivity)).mp
    calc
      _ ≤ (∑ x ∈ S, a x ^ 2) * ∑ x ∈ S, b x ^ 2 := Finset.sum_mul_sq_le_sq_mul_sq _ _ _
      _ ≤ epsilon ^ 2 * 4 := mul_le_mul hA hB (Finset.sum_nonneg fun x _ => sq_nonneg _) (sq_nonneg _)
      _ = _ := by ring
  calc
    _ ≤ ∑ x ∈ S, (‖h x‖ ^ 2 + a x * b x) := by
      apply Finset.sum_le_sum
      intro x _
      have hPoint := mul_le_mul_of_nonneg_right (norm_sub_norm_le (f x) (h x))
        (add_nonneg (norm_nonneg (f x)) (norm_nonneg (h x)))
      change ‖f x‖ ^ 2 ≤ ‖h x‖ ^ 2 + ‖f x - h x‖ * (‖f x‖ + ‖h x‖)
      nlinarith only [hPoint]
    _ = (∑ x ∈ S, ‖h x‖ ^ 2) + ∑ x ∈ S, a x * b x := Finset.sum_add_distrib
    _ ≤ _ := add_le_add le_rfl hprod

variable {m : ℕ} [NeZero m] {G : Type*} [Group G] [Fintype G]

/-- Squared displacement of a complex function under regular right translation. -/
def rightDisplacementSq (f : G → ℂ) (s : G) : ℝ := ∑ g, ‖f (g * s) - f g‖ ^ 2

/-- The squared coefficient mass of one radical frequency. -/
def radicalFrequencyMass (i : Multiplicative (ZMod m × ZMod m) →* G) (f : G → ℂ)
    (k : ZMod m × ZMod m) : ℝ := ∑ g, ‖radicalCoefficient i f k g‖ ^ 2

theorem radicalFrequencyMass_nonneg (i : Multiplicative (ZMod m × ZMod m) →* G) (f : G → ℂ)
    (k : ZMod m × ZMod m) : 0 ≤ radicalFrequencyMass i f k :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

/-- A normalizing element transports the frequency mass according to
the dual permutation of the radical coordinates. -/
theorem radicalFrequencyMass_le_image_add (i : Multiplicative (ZMod m × ZMod m) →* G) (f : G → ℂ)
    (s : G) (e dual : Equiv.Perm (ZMod m × ZMod m))
    (hAction : ∀ x, i (Multiplicative.ofAdd x) * s = s * i (Multiplicative.ofAdd (e x)))
    (hDual : ∀ k x, cyclicPairDot (e x) (dual k) = cyclicPairDot x k)
    (S : Finset (ZMod m × ZMod m)) (epsilon : ℝ) (he : 0 ≤ epsilon)
    (hf : (∑ g, ‖f g‖ ^ 2) ≤ 1) (hd : rightDisplacementSq f s ≤ epsilon ^ 2) :
    (∑ p ∈ S, radicalFrequencyMass i f p) ≤ (∑ p ∈ S.image dual, radicalFrequencyMass i f p) + 2 * epsilon := by
  classical
  let K := ZMod m × ZMod m
  let h (g : G) := f (g * s)
  let F (p : K × G) := radicalCoefficient i f p.1 p.2
  let W (p : K × G) := radicalCoefficient i h p.1 p.2
  have hEq : (∑ g : G, ‖h g‖ ^ 2) = ∑ g : G, ‖f g‖ ^ 2 := Equiv.sum_comp (Equiv.mulRight s) (fun g => ‖f g‖ ^ 2)
  have hF : (∑ p : K × G, ‖F p‖ ^ 2) ≤ 1 := by
    rw [Fintype.sum_prod_type]
    exact (sum_radicalCoefficient_sq_norm i f).le.trans hf
  have hW : (∑ p : K × G, ‖W p‖ ^ 2) ≤ 1 := by
    rw [Fintype.sum_prod_type]
    exact ((sum_radicalCoefficient_sq_norm i h).trans hEq).le.trans hf
  have hD : (∑ p : K × G, ‖F p - W p‖ ^ 2) ≤ epsilon ^ 2 := by
    rw [Fintype.sum_prod_type]
    change (∑ k : K, ∑ g : G, ‖radicalCoefficient i f k g - radicalCoefficient i h k g‖ ^ 2) ≤ epsilon ^ 2
    simp_rw [← radicalCoefficient_sub]
    rw [sum_radicalCoefficient_sq_norm i (f - h)]
    change (∑ g : G, ‖f g - f (g * s)‖ ^ 2) ≤ epsilon ^ 2
    simpa only [rightDisplacementSq, norm_sub_rev] using hd
  have hMass := squared_mass_le_of_displacement (S.product (Finset.univ : Finset G)) F W epsilon he hF hW hD
  have hCoeff (k : K) (g : G) : radicalCoefficient i h k g = radicalCoefficient i f (dual k) (g * s) :=
    radicalCoefficient_rightMul_normalizing i f s g e k (dual k) hAction (hDual k)
  have hSlice (k : K) : (∑ g : G, ‖radicalCoefficient i h k g‖ ^ 2) = radicalFrequencyMass i f (dual k) := by
    simp only [hCoeff, radicalFrequencyMass]
    exact Equiv.sum_comp (Equiv.mulRight s) (fun g => ‖radicalCoefficient i f (dual k) g‖ ^ 2)
  have hSumF : (∑ p ∈ S.product (Finset.univ : Finset G), ‖F p‖ ^ 2) =
      ∑ k ∈ S, ∑ g : G, ‖F (k, g)‖ ^ 2 :=
    Finset.sum_product S (Finset.univ : Finset G) (fun p => ‖F p‖ ^ 2)
  have hSumW : (∑ p ∈ S.product (Finset.univ : Finset G), ‖W p‖ ^ 2) =
      ∑ k ∈ S, ∑ g : G, ‖W (k, g)‖ ^ 2 :=
    Finset.sum_product S (Finset.univ : Finset G) (fun p => ‖W p‖ ^ 2)
  rw [hSumF, hSumW] at hMass
  change (∑ p ∈ S, radicalFrequencyMass i f p) ≤ (∑ p ∈ S, ∑ g : G, ‖radicalCoefficient i h p g‖ ^ 2) +
    2 * epsilon at hMass
  simp only [hSlice] at hMass
  rw [Finset.sum_image (fun x _ y _ hxy => dual.injective hxy)]
  exact hMass

/-- Translating in the radical pays the squared phase displacement on
each frequency with its exact Fourier mass. -/
theorem rightDisplacementSq_radical_eq (i : Multiplicative (ZMod m × ZMod m) →* G) (f : G → ℂ)
    (u : ZMod m × ZMod m) :
    rightDisplacementSq f (i (Multiplicative.ofAdd u)) = ∑ k : ZMod m × ZMod m,
      radicalFrequencyMass i f k * cyclicPhasePenalty (cyclicPairDot u k) := by
  let h (g : G) := f (g * i (Multiplicative.ofAdd u))
  have hh : rightDisplacementSq f (i (Multiplicative.ofAdd u)) = ∑ g : G, ‖(h - f) g‖ ^ 2 := rfl
  rw [hh, ← sum_radicalCoefficient_sq_norm i (h - f)]
  apply Finset.sum_congr rfl
  intro k _
  simp only [radicalCoefficient_sub, h, radicalCoefficient_rightMul_radical, radicalFrequencyMass, cyclicPhasePenalty,
    Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro g _
  rw [← sub_one_mul, norm_mul, mul_pow, mul_comm]

end

end QLDPCEncoding.CongruenceSeed
