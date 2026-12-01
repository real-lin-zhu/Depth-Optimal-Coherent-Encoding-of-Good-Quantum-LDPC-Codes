import QLDPCEncoding.WalkMixing
import Mathlib.Analysis.Real.Sqrt

/-!
# Displacement bounds and amplification for finite walks
-/

namespace QLDPCEncoding

noncomputable section

variable {I J X : Type*} [Fintype I] [Fintype J] [Fintype X]

def squareDisplacement (p : Equiv.Perm X) (f : X → ℝ) : ℝ :=
  sumSquares (fun x => f (p x) - f x)

theorem squareDisplacement_eq (p : Equiv.Perm X) (f : X → ℝ) :
    squareDisplacement p f = 2 * (sumSquares f - ∑ x, f x * f (p x)) := by
  calc
    _ = ∑ x, (f (p x) ^ 2 + f x ^ 2 - 2 * (f x * f (p x))) := by
      apply Finset.sum_congr rfl
      intro x _
      ring
    _ = _ := by
      simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, sumSquares]
      rw [Equiv.sum_comp p (fun x => f x ^ 2)]
      ring

theorem squareDisplacement_le_four (p : Equiv.Perm X) (f : X → ℝ) :
    squareDisplacement p f ≤ 4 * sumSquares f := by
  calc
    _ ≤ ∑ x, (2 * f (p x) ^ 2 + 2 * f x ^ 2) := by
      apply Finset.sum_le_sum
      intro x _
      change (f (p x) - f x) ^ 2 ≤ _
      nlinarith only [sq_nonneg (f (p x) + f x)]
    _ = _ := by
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum, sumSquares]
      rw [Equiv.sum_comp p (fun x => f x ^ 2)]
      ring

theorem squareDisplacement_add_le (p : Equiv.Perm X) (f g : X → ℝ) :
    squareDisplacement p (f + g) ≤ 2 * (squareDisplacement p f + squareDisplacement p g) := by
  simp only [squareDisplacement, sumSquares, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro x _
  change (f (p x) + g (p x) - (f x + g x)) ^ 2 ≤ 2 * ((f (p x) - f x) ^ 2 + (g (p x) - g x) ^ 2)
  nlinarith only [sq_nonneg (f (p x) - f x - (g (p x) - g x))]

def meanSquareDisplacement (step : I → Equiv.Perm X) (f : X → ℝ) : ℝ :=
  (∑ i, squareDisplacement (step i) f) / Fintype.card I

theorem meanSquareDisplacement_nonneg (step : I → Equiv.Perm X) (f : X → ℝ) :
    0 ≤ meanSquareDisplacement step f :=
  div_nonneg (Finset.sum_nonneg fun _ _ => sumSquares_nonneg _) (by positivity)

variable [Nonempty I]

theorem meanSquareDisplacement_eq (step : I → Equiv.Perm X) (f : X → ℝ) :
    meanSquareDisplacement step f = 2 * (sumSquares f - ∑ x, f x * walkAverage step f x) := by
  have hi : (Fintype.card I : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hsum : (∑ i : I, ∑ x : X, f x * f (step i x)) = ∑ x, f x * ∑ i, f (step i x) := by
    rw [Finset.sum_comm]
    simp only [Finset.mul_sum]
  simp only [meanSquareDisplacement, squareDisplacement_eq, ← Finset.mul_sum, Finset.sum_sub_distrib,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul, walkAverage, ← mul_div_assoc, ← Finset.sum_div]
  rw [hsum]
  field_simp

theorem meanSquareDisplacement_le_four (step : I → Equiv.Perm X) (f : X → ℝ) :
    meanSquareDisplacement step f ≤ 4 * sumSquares f := by
  have hi : 0 < (Fintype.card I : ℝ) := by exact_mod_cast Fintype.card_pos
  apply (div_le_iff₀ hi).mpr
  calc
    _ ≤ ∑ _i : I, 4 * sumSquares f := Finset.sum_le_sum (fun i _ => squareDisplacement_le_four (step i) f)
    _ = _ := by simp [mul_comm]

omit [Nonempty I] in
theorem meanSquareDisplacement_add_le (step : I → Equiv.Perm X) (f g : X → ℝ) :
    meanSquareDisplacement step (f + g) ≤ 2 * (meanSquareDisplacement step f + meanSquareDisplacement step g) := by
  simp only [meanSquareDisplacement, ← add_div, ← mul_div_assoc, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun i _ => squareDisplacement_add_le (step i) f g) (by positivity)

theorem walkAverage_sumSquares_le (step : I → Equiv.Perm X) (f : X → ℝ) :
    sumSquares (walkAverage step f) ≤ sumSquares f := by
  have hi : 0 < (Fintype.card I : ℝ) := by exact_mod_cast Fintype.card_pos
  have h (x : X) : walkAverage step f x ^ 2 ≤ (∑ i, f (step i x) ^ 2) / Fintype.card I := by
    have hs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset I) (fun _ => (1 : ℝ)) (fun i => f (step i x))
    simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at hs
    rw [walkAverage, div_pow]
    apply (div_le_iff₀ (sq_pos_of_pos hi)).mpr
    calc
      _ ≤ Fintype.card I * ∑ i, (f (step i x)) ^ 2 := hs
      _ = _ := by field_simp
  calc
    _ ≤ ∑ x, (∑ i, f (step i x) ^ 2) / Fintype.card I := Finset.sum_le_sum (fun x _ => h x)
    _ = _ := by
      rw [← Finset.sum_div, Finset.sum_comm]
      simp_rw [Equiv.sum_comp (step _) (fun x => f x ^ 2)]
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, sumSquares]
      rw [mul_comm, mul_div_cancel_right₀ _ hi.ne']

variable [Nonempty X]

omit [Nonempty I] in
private theorem walk_pairing_le_of_norm (step : I → Equiv.Perm X) {lam : ℝ} (hlam : 0 ≤ lam)
    (hwalk : WalkNormBound step lam) (f : X → ℝ) (hf : ∑ x, f x = 0) :
    ∑ x, f x * walkAverage step f x ≤ lam * sumSquares f := by
  have he : centered f = f := by funext x; simp [centered, hf]
  have hs := walk_correlation_sq_le step hwalk f f
  rw [he, ← pow_two, ← mul_pow] at hs
  have hp : 0 ≤ lam * sumSquares f := mul_nonneg hlam (sumSquares_nonneg _)
  by_contra! h
  exact (not_lt_of_ge hs) ((sq_lt_sq₀ hp (hp.trans h.le)).mpr h)

/-- A seed norm bound controls the squared distance to the constants by
the average displacement. -/
theorem centered_le_displacement (step : I → Equiv.Perm X) {lam : ℝ} (hlam : 0 ≤ lam)
    (hwalk : WalkNormBound step lam) (f : X → ℝ) :
    2 * (1 - lam) * sumSquares (centered f) ≤ meanSquareDisplacement step f := by
  have he (p : Equiv.Perm X) : squareDisplacement p (centered f) = squareDisplacement p f := by
    unfold squareDisplacement
    congr 1
    funext x
    unfold centered
    ring
  have hmean : meanSquareDisplacement step (centered f) = meanSquareDisplacement step f := by
    unfold meanSquareDisplacement
    simp only [he]
  rw [← hmean, meanSquareDisplacement_eq]
  have h := walk_pairing_le_of_norm step hlam hwalk (centered f) (sum_centered f)
  linarith only [h]

def lazyWalkSteps (step : I → Equiv.Perm X) (p : Bool × I) : Equiv.Perm X :=
  if p.1 then step p.2 else Equiv.refl X

omit [Fintype X] [Nonempty X] in
private theorem walkAverage_lazy (step : I → Equiv.Perm X) (f : X → ℝ) (x : X) :
    walkAverage (lazyWalkSteps step) f x = (f x + walkAverage step f x) / 2 := by
  have hi : (Fintype.card I : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  simp only [walkAverage, Fintype.sum_prod_type, Fintype.sum_bool, Fintype.card_prod, Fintype.card_bool,
    lazyWalkSteps, Bool.false_eq_true, if_false, Equiv.refl_apply, ite_true, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, Nat.cast_mul, Nat.cast_ofNat]
  field_simp
  ring

omit [Nonempty X] in
/-- Adding an identity copy removes the lower-end spectral obstruction
and gives a norm bound using only the upper Rayleigh bound. -/
theorem lazyWalkSteps_norm (step : I → Equiv.Perm X) {lam : ℝ} (hlam : -1 ≤ lam)
    (hR : ∀ f : X → ℝ, (∑ x, f x) = 0 → ∑ x, f x * walkAverage step f x ≤ lam * sumSquares f) :
    WalkNormBound (lazyWalkSteps step) (Real.sqrt ((1 + lam) / 2)) := by
  intro f hf
  have h := hR f hf
  have hc := walkAverage_sumSquares_le step f
  have he : sumSquares (walkAverage (lazyWalkSteps step) f) =
      (sumSquares f + 2 * (∑ x, f x * walkAverage step f x) + sumSquares (walkAverage step f)) / 4 := by
    calc
      _ = ∑ x, (f x ^ 2 + 2 * (f x * walkAverage step f x) + walkAverage step f x ^ 2) / 4 := by
        apply Finset.sum_congr rfl
        intro x _
        rw [walkAverage_lazy]
        ring
      _ = _ := by simp only [sumSquares, ← Finset.sum_div, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [he, Real.sq_sqrt (by linarith only [hlam])]
  linarith only [h, hc]

variable [Nonempty J]

def composedWalkSteps (p : I → Equiv.Perm X) (q : J → Equiv.Perm X) (k : I × J) : Equiv.Perm X :=
  (p k.1).trans (q k.2)

omit [Fintype X] [Nonempty X] [Nonempty I] [Nonempty J] in
theorem walkAverage_composed (p : I → Equiv.Perm X) (q : J → Equiv.Perm X) (f : X → ℝ) :
    walkAverage (composedWalkSteps p q) f = walkAverage p (walkAverage q f) := by
  funext x
  simp only [walkAverage, Fintype.sum_prod_type, Fintype.card_prod, Nat.cast_mul, composedWalkSteps,
    Equiv.trans_apply, ← Finset.sum_div, div_div, mul_comm (Fintype.card J : ℝ)]

omit [Nonempty X] [Nonempty I] in
theorem WalkNormBound.compose {p : I → Equiv.Perm X} {q : J → Equiv.Perm X} {lam μ : ℝ}
    (hp : WalkNormBound p lam) (hq : WalkNormBound q μ) : WalkNormBound (composedWalkSteps p q) (lam * μ) := by
  intro f hf
  have hm : ∑ x, walkAverage q f x = 0 := (sum_walkAverage q f).trans hf
  rw [walkAverage_composed, mul_pow]
  calc
    _ ≤ lam ^ 2 * sumSquares (walkAverage q f) := hp _ hm
    _ ≤ lam ^ 2 * (μ ^ 2 * sumSquares f) := mul_le_mul_of_nonneg_left (hq f hf) (sq_nonneg _)
    _ = _ := by ring

end

end QLDPCEncoding
