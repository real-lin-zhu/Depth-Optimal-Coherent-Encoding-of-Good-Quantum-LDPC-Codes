import QLDPCEncoding.CongruenceFourier
import QLDPCEncoding.CongruenceShearGeometry

/-!
# Fourier coefficients along an abelian radical

Analyze the function on each translate of the two cyclic directions.
Averaging the coefficients over all base points avoids choosing coset
representatives. Translation multiplies each coefficient by its
character, and a normalizing shear reindexes the frequencies.
-/

namespace QLDPCEncoding.CongruenceSeed

noncomputable section

variable {m : ℕ} [NeZero m]

/-- The pairing of a position in the radical with a frequency. -/
def cyclicPairDot (x k : ZMod m × ZMod m) : ZMod m := x.1 * k.1 + x.2 * k.2

theorem cyclicPairDFT_addRight (f : ZMod m × ZMod m → ℂ) (u k : ZMod m × ZMod m) :
    cyclicPairDFT (fun x => f (x + u)) k = ZMod.stdAddChar (cyclicPairDot u k) * cyclicPairDFT f k := by
  rw [cyclicPairDFT_apply, cyclicPairDFT_apply, Finset.mul_sum]
  change (∑ x : ZMod m × ZMod m, ZMod.stdAddChar (-cyclicPairDot x k) * f (x + u)) =
    ∑ x : ZMod m × ZMod m, ZMod.stdAddChar (cyclicPairDot u k) * (ZMod.stdAddChar (-cyclicPairDot x k) * f x)
  calc
    _ = ∑ x : ZMod m × ZMod m, ZMod.stdAddChar (cyclicPairDot u k) *
        (ZMod.stdAddChar (-cyclicPairDot (x + u) k) * f (x + u)) := by
      apply Finset.sum_congr rfl
      intro x _
      rw [← mul_assoc, ← AddChar.map_add_eq_mul]
      have h : cyclicPairDot u k + (-cyclicPairDot (x + u) k) = -cyclicPairDot x k := by
        change u.1 * k.1 + u.2 * k.2 + (-((x.1 + u.1) * k.1 + (x.2 + u.2) * k.2)) =
          -(x.1 * k.1 + x.2 * k.2)
        ring
      rw [h]
    _ = _ := Equiv.sum_comp (Equiv.addRight u) (fun x =>
      ZMod.stdAddChar (cyclicPairDot u k) * (ZMod.stdAddChar (-cyclicPairDot x k) * f x))

theorem cyclicPairDFT_comp_perm (f : ZMod m × ZMod m → ℂ) (e : Equiv.Perm (ZMod m × ZMod m))
    (k j : ZMod m × ZMod m) (h : ∀ x, cyclicPairDot (e x) j = cyclicPairDot x k) :
    cyclicPairDFT (fun x => f (e x)) k = cyclicPairDFT f j := by
  rw [cyclicPairDFT_apply, cyclicPairDFT_apply]
  change (∑ x : ZMod m × ZMod m, ZMod.stdAddChar (-cyclicPairDot x k) * f (e x)) =
    ∑ x : ZMod m × ZMod m, ZMod.stdAddChar (-cyclicPairDot x j) * f x
  calc
    _ = ∑ x : ZMod m × ZMod m, ZMod.stdAddChar (-cyclicPairDot (e x) j) * f (e x) := by
      exact Finset.sum_congr rfl fun x _ => by rw [h x]
    _ = _ := Equiv.sum_comp e (fun x => ZMod.stdAddChar (-cyclicPairDot x j) * f x)

omit [NeZero m] in
theorem cyclicPairDot_vertical_dual (a : ℤ) (x p : ZMod m × ZMod m) :
    cyclicPairDot (verticalFrequencyShear a x) (horizontalFrequencyShear (-a) p) = cyclicPairDot x p := by
  change x.1 * (p.1 + ((-a : ℤ) : ZMod m) * p.2) + (x.2 + (a : ZMod m) * x.1) * p.2 = x.1 * p.1 + x.2 * p.2
  push_cast
  ring

omit [NeZero m] in
theorem cyclicPairDot_horizontal_dual (a : ℤ) (x p : ZMod m × ZMod m) :
    cyclicPairDot (horizontalFrequencyShear a x) (verticalFrequencyShear (-a) p) = cyclicPairDot x p := by
  change (x.1 + (a : ZMod m) * x.2) * p.1 + x.2 * (p.2 + ((-a : ℤ) : ZMod m) * p.1) = x.1 * p.1 + x.2 * p.2
  push_cast
  ring

variable {G : Type*} [Group G] [Fintype G]

/-- The normalized Fourier coefficient of the restriction to the
translate of the radical at a base point `g`. -/
def radicalCoefficient (i : Multiplicative (ZMod m × ZMod m) →* G) (f : G → ℂ)
    (k : ZMod m × ZMod m) (g : G) : ℂ :=
  cyclicPairDFT (fun x => f (g * i (Multiplicative.ofAdd x))) k / (m : ℂ) ^ 2

omit [Fintype G] in
theorem radicalCoefficient_sub (i : Multiplicative (ZMod m × ZMod m) →* G) (f h : G → ℂ)
    (k : ZMod m × ZMod m) (g : G) :
    radicalCoefficient i (f - h) k g = radicalCoefficient i f k g - radicalCoefficient i h k g := by
  simp only [radicalCoefficient, cyclicPairDFT_apply, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib, sub_div]

/-- Summing the normalized coefficients over frequencies and base
points preserves the squared norm of the original function. -/
theorem sum_radicalCoefficient_sq_norm (i : Multiplicative (ZMod m × ZMod m) →* G) (f : G → ℂ) :
    (∑ k : ZMod m × ZMod m, ∑ g : G, ‖radicalCoefficient i f k g‖ ^ 2) = ∑ g : G, ‖f g‖ ^ 2 := by
  have hm : (m : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne m
  have hnorm : ‖(m : ℂ) ^ 2‖ = (m : ℝ) ^ 2 := by
    rw [norm_pow, ← Complex.ofReal_natCast, Complex.norm_real, Real.norm_of_nonneg (Nat.cast_nonneg _)]
  have hSum (x : ZMod m × ZMod m) : (∑ g : G, ‖f (g * i (Multiplicative.ofAdd x))‖ ^ 2) = ∑ g : G, ‖f g‖ ^ 2 :=
    Equiv.sum_comp (Equiv.mulRight (i (Multiplicative.ofAdd x))) (fun g => ‖f g‖ ^ 2)
  have hScale : (∑ g : G, ∑ x : ZMod m × ZMod m, ‖f (g * i (Multiplicative.ofAdd x))‖ ^ 2) =
      (m : ℝ) ^ 2 * ∑ g : G, ‖f g‖ ^ 2 := by
    rw [Finset.sum_comm]
    simp only [hSum]
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_prod, ZMod.card, Nat.cast_mul, pow_two]
  calc
    _ = ∑ g : G, ((m : ℝ) ^ 2 * ∑ x : ZMod m × ZMod m, ‖f (g * i (Multiplicative.ofAdd x))‖ ^ 2) /
          ((m : ℝ) ^ 2) ^ 2 := by
      rw [Finset.sum_comm]
      simp only [radicalCoefficient, norm_div, div_pow, hnorm, ← Finset.sum_div, cyclicPairDFT_sum_sq_norm]
    _ = ((m : ℝ) ^ 2 * ((m : ℝ) ^ 2 * ∑ g : G, ‖f g‖ ^ 2)) / ((m : ℝ) ^ 2) ^ 2 := by
      rw [← Finset.sum_div, ← Finset.mul_sum, hScale]
    _ = _ := by field_simp [hm]

omit [Fintype G] in
theorem radicalCoefficient_rightMul_radical (i : Multiplicative (ZMod m × ZMod m) →* G) (f : G → ℂ)
    (u k : ZMod m × ZMod m) (g : G) :
    radicalCoefficient i (fun h => f (h * i (Multiplicative.ofAdd u))) k g =
      ZMod.stdAddChar (cyclicPairDot u k) * radicalCoefficient i f k g := by
  have h : (fun x : ZMod m × ZMod m => f ((g * i (Multiplicative.ofAdd x)) * i (Multiplicative.ofAdd u))) =
      fun x => f (g * i (Multiplicative.ofAdd (x + u))) := by
    funext x
    rw [mul_assoc, ← map_mul]
    rfl
  unfold radicalCoefficient
  rw [h, cyclicPairDFT_addRight (fun x => f (g * i (Multiplicative.ofAdd x))) u k, mul_div_assoc]

omit [Fintype G] in
theorem radicalCoefficient_rightMul_normalizing (i : Multiplicative (ZMod m × ZMod m) →* G)
    (f : G → ℂ) (s g : G) (e : Equiv.Perm (ZMod m × ZMod m)) (k j : ZMod m × ZMod m)
    (hAction : ∀ x, i (Multiplicative.ofAdd x) * s = s * i (Multiplicative.ofAdd (e x)))
    (hDual : ∀ x, cyclicPairDot (e x) j = cyclicPairDot x k) :
    radicalCoefficient i (fun h => f (h * s)) k g = radicalCoefficient i f j (g * s) := by
  have h : (fun x : ZMod m × ZMod m => f ((g * i (Multiplicative.ofAdd x)) * s)) =
      fun x => f ((g * s) * i (Multiplicative.ofAdd (e x))) := by
    funext x
    rw [mul_assoc, hAction, mul_assoc]
  unfold radicalCoefficient
  rw [h, cyclicPairDFT_comp_perm (fun x => f (g * s * i (Multiplicative.ofAdd x))) e k j hDual]

end

end QLDPCEncoding.CongruenceSeed
