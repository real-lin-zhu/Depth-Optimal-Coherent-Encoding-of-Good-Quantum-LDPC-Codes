import QLDPCEncoding.CongruenceDiagonal
import QLDPCEncoding.CongruenceRootDisplacement
import QLDPCEncoding.CayleyFamily

/-!
# Uniform spectral expansion of the three-dimensional congruence seed

The fixed generators are the signed even elementary matrices and the
two-coordinate diagonal signs. Fourier control along the elementary
subgroups and bounded factorization give a uniform displacement bound.
Adding identity labels gives an absolute norm gap.
-/

namespace QLDPCEncoding.CongruenceSeed

noncomputable section

abbrev SLThreeRootLabel := {p : Fin 3 × Fin 3 // p.1 ≠ p.2}

instance : Nonempty SLThreeRootLabel := ⟨⟨(0, 1), by decide⟩⟩

abbrev SLThreeLabel := (Bool × SLThreeRootLabel) ⊕ SLThreeRootLabel

instance slThreeSeedFintype (t : ℕ) : Fintype (Group (Fin 3) t) := Fintype.ofFinite _

/-- Twelve signed elementary steps and six labels for diagonal signs. -/
def slThreeGenerator (t : ℕ) : SLThreeLabel → Group (Fin 3) t
  | .inl (b, r) => evenIntegerTransvection t r.2 (if b then 1 else -1)
  | .inr r => pairSign t r.2

def slThreeInverseLabel : Equiv.Perm SLThreeLabel :=
  (Equiv.boolNot.prodCongr (Equiv.refl _)).sumCongr (Equiv.refl _)

private theorem evenIntegerTransvection_inv (t : ℕ) {a b : Fin 3} (hab : a ≠ b) (z : ℤ) :
    (evenIntegerTransvection t hab z)⁻¹ = evenIntegerTransvection t hab (-z) := by
  apply inv_eq_of_mul_eq_one_left
  rw [← evenIntegerTransvection_add, neg_add_cancel]
  apply Subtype.ext
  apply Subtype.ext
  rw [evenIntegerTransvection_matrix]
  simp

theorem slThreeGenerator_inverse (t : ℕ) (i : SLThreeLabel) :
    slThreeGenerator t (slThreeInverseLabel i) = (slThreeGenerator t i)⁻¹ := by
  rcases i with ⟨b, r⟩ | r
  · cases b <;> simp [slThreeInverseLabel, slThreeGenerator, evenIntegerTransvection_inv]
  · exact (pairSign_inv t r.2).symm

private def slThreeThreshold : ℝ :=
  1 / (1 + (4 : ℝ) ^ 16 * (16 / outsidePhasePenalty + 65))

private theorem slThreeThreshold_pos : 0 < slThreeThreshold := by
  have hc := outsidePhasePenalty_pos
  unfold slThreeThreshold
  positivity

private theorem slThreeThreshold_le_one : slThreeThreshold ≤ 1 := by
  have hc := outsidePhasePenalty_pos
  unfold slThreeThreshold
  apply (div_le_iff₀ (by positivity)).mpr
  simp only [one_mul]
  have h : 0 ≤ (4 : ℝ) ^ 16 * (16 / outsidePhasePenalty + 65) := by positivity
  linarith only [h]

private theorem slThreeThreshold_control :
    (4 : ℝ) ^ 16 * (16 * slThreeThreshold ^ 2 / outsidePhasePenalty +
      64 * slThreeThreshold + slThreeThreshold ^ 2) ≤ 1 := by
  let e := slThreeThreshold
  let c := outsidePhasePenalty
  have he : 0 < e := slThreeThreshold_pos
  have hpow : e ^ 2 ≤ e := by
    exact (pow_two e).symm ▸ (mul_le_of_le_one_right he.le slThreeThreshold_le_one)
  have hc : 0 < c := outsidePhasePenalty_pos
  have h1 : 16 * e ^ 2 / c ≤ 16 * e / c :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hpow (by norm_num)) hc.le
  have h2 : 16 * e ^ 2 / c + 64 * e + e ^ 2 ≤ (16 / c + 65) * e := by
    calc
      _ ≤ 16 * e / c + 64 * e + e := by linarith only [h1, hpow]
      _ = _ := by ring
  change (4 : ℝ) ^ 16 * (16 * e ^ 2 / c + 64 * e + e ^ 2) ≤ 1
  calc
    _ ≤ (4 : ℝ) ^ 16 * ((16 / c + 65) * e) := mul_le_mul_of_nonneg_left h2 (by positivity)
    _ = ((4 : ℝ) ^ 16 * (16 / c + 65)) / (1 + (4 : ℝ) ^ 16 * (16 / c + 65)) := by
      unfold e slThreeThreshold
      change (4 : ℝ) ^ 16 * ((16 / c + 65) * (1 / (1 + (4 : ℝ) ^ 16 * (16 / c + 65)))) = _
      ring
    _ ≤ 1 := by
      apply (div_le_iff₀ (by positivity)).mpr
      linarith

private theorem slThree_unit_displacement (t : ℕ) (f : Group (Fin 3) t → ℝ)
    (hf : ∑ g, f g = 0) (hf₁ : sumSquares f = 1) :
    slThreeThreshold ^ 2 ≤ ∑ i, rightDisplacementSq (fun g => (f g : ℂ)) (slThreeGenerator t i) := by
  let F := fun g => (f g : ℂ)
  let e := slThreeThreshold
  let d := 16 * e ^ 2 / outsidePhasePenalty + 64 * e + e ^ 2
  have he : 0 ≤ e := slThreeThreshold_pos.le
  have hc := outsidePhasePenalty_pos
  have hd : 0 ≤ d := by positivity
  have hFnorm : (∑ g, ‖F g‖ ^ 2) ≤ 1 := by
    simpa only [F, Complex.norm_real, Real.norm_eq_abs, sq_abs] using (show (∑ g, f g ^ 2) ≤ 1 from hf₁.le)
  change e ^ 2 ≤ ∑ i, rightDisplacementSq F (slThreeGenerator t i)
  by_contra! hSmall
  have hGen (i : SLThreeLabel) : rightDisplacementSq F (slThreeGenerator t i) ≤ e ^ 2 :=
    (Finset.single_le_sum (fun j _ => rightDisplacementSq_nonneg F (slThreeGenerator t j)) (Finset.mem_univ i)).trans hSmall.le
  have hRoot {a b : Fin 3} (hab : a ≠ b) (z : ℤ) (hz : z = 1 ∨ z = -1) :
      rightDisplacementSq F (evenIntegerTransvection t hab z) ≤ e ^ 2 := by
    let r : SLThreeRootLabel := ⟨(a, b), hab⟩
    rcases hz with rfl | rfl
    · exact hGen (.inl (true, r))
    · exact hGen (.inl (false, r))
  have hFactor (g : Group (Fin 3) t)
      (hg : IsEvenTransvection g ∨ ∃ (a b : Fin 3) (hab : a ≠ b), g = pairSign t hab) :
      rightDisplacementSq F g ≤ d := by
    rcases hg with ⟨a, b, hab, x, rfl⟩ | ⟨a, b, hab, rfl⟩
    · exact (slThree_evenTransvection_displacement_le t F e he hFnorm hRoot hab x).trans
        (le_add_of_nonneg_right (sq_nonneg e))
    · exact (hGen (.inr ⟨(a, b), hab⟩)).trans (le_add_of_nonneg_left (by positivity))
  have hAll (g : Group (Fin 3) t) : rightDisplacementSq F g ≤ 1 := by
    obtain ⟨s, hs, rfl, hS⟩ := slThree_bounded_factors g
    calc
      _ ≤ (4 : ℝ) ^ s.length * d := rightDisplacementSq_list_prod_le F s hd (fun x hx => hFactor x (hS x hx))
      _ ≤ (4 : ℝ) ^ 16 * d := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hs) hd
      _ ≤ 1 := slThreeThreshold_control
  have hSum := Finset.sum_le_sum (fun g (_ : g ∈ Finset.univ) => hAll g)
  change (∑ g, rightDisplacementSq (fun x => (f x : ℂ)) g) ≤ ∑ _g : Group (Fin 3) t, (1 : ℝ) at hSum
  rw [sum_rightDisplacementSq_ofReal f hf, hf₁] at hSum
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at hSum
  have hCard : 0 < (Fintype.card (Group (Fin 3) t) : ℝ) := by exact_mod_cast Fintype.card_pos
  linarith only [hSum, hCard]

private theorem rightDisplacementSq_ofReal_div {G : Type*} [_root_.Group G] [Fintype G]
    (f : G → ℝ) (q : ℝ) (s : G) :
    rightDisplacementSq (fun g => ((f g / q : ℝ) : ℂ)) s =
      rightDisplacementSq (fun g => (f g : ℂ)) s / q ^ 2 := by
  simp only [rightDisplacementSq, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, sq_abs,
    ← sub_div, div_pow, ← Finset.sum_div]

/-- The total squared displacement across the fixed list is uniformly
positive per unit squared norm on mean-zero functions. -/
theorem slThree_generator_displacement (t : ℕ) (f : Group (Fin 3) t → ℝ) (hf : ∑ g, f g = 0) :
    slThreeThreshold ^ 2 * sumSquares f ≤ ∑ i, rightDisplacementSq (fun g => (f g : ℂ)) (slThreeGenerator t i) := by
  by_cases hz : sumSquares f = 0
  · rw [hz, mul_zero]
    exact Finset.sum_nonneg fun _ _ => rightDisplacementSq_nonneg _ _
  have hpos : 0 < sumSquares f := lt_of_le_of_ne (sumSquares_nonneg f) (Ne.symm hz)
  let q := Real.sqrt (sumSquares f)
  have hq : q ^ 2 = sumSquares f := Real.sq_sqrt hpos.le
  let F := fun g => f g / q
  have hMean : ∑ g, F g = 0 := by simp only [F, ← Finset.sum_div, hf, zero_div]
  have hSq : sumSquares F = 1 := by
    simp only [sumSquares, F, div_pow, ← Finset.sum_div]
    change sumSquares f / q ^ 2 = 1
    rw [hq, div_self hz]
  have h := slThree_unit_displacement t F hMean hSq
  simp only [F, rightDisplacementSq_ofReal_div, ← Finset.sum_div, hq] at h
  exact (le_div_iff₀ hpos).mp h

abbrev SLThreeLazyLabel := Bool × SLThreeLabel

def slThreeLazyGenerator (t : ℕ) : SLThreeLazyLabel → Group (Fin 3) t := lazyCayleyGenerator (slThreeGenerator t)

def slThreeLazyInverseLabel : Equiv.Perm SLThreeLazyLabel := (Equiv.refl Bool).prodCongr slThreeInverseLabel

theorem slThreeLazyGenerator_inverse (t : ℕ) (i : SLThreeLazyLabel) :
    slThreeLazyGenerator t (slThreeLazyInverseLabel i) = (slThreeLazyGenerator t i)⁻¹ := by
  rcases i with ⟨b, i⟩
  cases b <;> simp [slThreeLazyGenerator, slThreeLazyInverseLabel, lazyCayleyGenerator, slThreeGenerator_inverse]

/-- The lazy labelled walks of all levels have one common norm bound below one. -/
theorem slThree_uniform_walkNorm : ∃ lam : ℝ, 0 ≤ lam ∧ lam < 1 ∧ ∀ t,
    WalkNormBound (fun i => Equiv.mulRight (slThreeLazyGenerator t i)) lam := by
  let d : ℝ := slThreeThreshold ^ 2 / (2 * Fintype.card SLThreeLabel)
  have hCard : (1 : ℝ) ≤ Fintype.card SLThreeLabel := by
    exact_mod_cast (Fintype.card_pos : 0 < Fintype.card SLThreeLabel)
  have hE := slThreeThreshold_pos
  have hd : 0 < d := by positivity
  have hd₁ : d ≤ 1 := by
    apply (div_le_iff₀ (by positivity : (0 : ℝ) < 2 * Fintype.card SLThreeLabel)).mpr
    have hpow : slThreeThreshold ^ 2 ≤ 1 := pow_le_one₀ hE.le slThreeThreshold_le_one
    linarith only [hCard, hpow]
  let lam := Real.sqrt ((1 + (1 - d)) / 2)
  have hlam : lam < 1 := (Real.sqrt_lt' (by norm_num)).mpr (by linarith only [hd])
  refine ⟨lam, Real.sqrt_nonneg _, hlam, fun t => ?_⟩
  rw [slThreeLazyGenerator, lazyCayleyGenerator_step]
  apply lazyWalkSteps_norm _ (show -1 ≤ 1 - d by linarith only [hd₁])
  intro f hf
  exact cayleyRayleigh_le_of_displacement (slThreeGenerator t) f (slThree_generator_displacement t f hf)

end

end QLDPCEncoding.CongruenceSeed
