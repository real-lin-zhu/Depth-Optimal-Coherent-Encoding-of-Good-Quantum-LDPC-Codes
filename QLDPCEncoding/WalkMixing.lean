import QLDPCEncoding.Incidence
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Logic.Equiv.Bool

/-!
# Mixing for labelled finite walks

Each label contributes a permutation, including repeated labels. The
spectral hypothesis is the squared norm bound on mean-zero real functions.
The estimates use the counting inner product.
-/

namespace QLDPCEncoding

noncomputable section

open scoped BigOperators

variable {I X : Type*} [Fintype I] [Fintype X]

/-- The normalized walk is the average over the labels. -/
def walkAverage (step : I → Equiv.Perm X) (f : X → ℝ) (x : X) : ℝ :=
  (∑ i, f (step i x)) / Fintype.card I

def sumSquares (f : X → ℝ) : ℝ := ∑ x, f x ^ 2

theorem sumSquares_nonneg (f : X → ℝ) : 0 ≤ sumSquares f :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

/-- Operator norm at most `lam` on the orthogonal complement of the constants,
expressed using squared norms. The applications assume `0 ≤ lam`. -/
def WalkNormBound (step : I → Equiv.Perm X) (lam : ℝ) : Prop :=
  ∀ f : X → ℝ, (∑ x, f x) = 0 → sumSquares (walkAverage step f) ≤ lam ^ 2 * sumSquares f

def centered (f : X → ℝ) (x : X) : ℝ := f x - (∑ y, f y) / Fintype.card X

variable [Nonempty I] [Nonempty X]

omit [Nonempty X] in
theorem sum_walkAverage (step : I → Equiv.Perm X) (f : X → ℝ) :
    ∑ x, walkAverage step f x = ∑ x, f x := by
  have hi : (Fintype.card I : ℝ) ≠ 0 := by exact_mod_cast (Fintype.card_ne_zero : Fintype.card I ≠ 0)
  have hs (i : I) : ∑ x, f (step i x) = ∑ x, f x := Equiv.sum_comp (step i) f
  simp only [walkAverage, ← Finset.sum_div]
  rw [Finset.sum_comm]
  simp only [hs, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  field_simp

theorem sum_centered (f : X → ℝ) : ∑ x, centered f x = 0 := by
  have hx : (Fintype.card X : ℝ) ≠ 0 := by exact_mod_cast (Fintype.card_ne_zero : Fintype.card X ≠ 0)
  simp only [centered, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  field_simp
  ring

theorem sumSquares_centered_le (f : X → ℝ) : sumSquares (centered f) ≤ sumSquares f := by
  let m : ℝ := (∑ y, f y) / Fintype.card X
  have hx : (Fintype.card X : ℝ) ≠ 0 := by exact_mod_cast (Fintype.card_ne_zero : Fintype.card X ≠ 0)
  have hm : (Fintype.card X : ℝ) * m = ∑ y, f y := by
    dsimp only [m]
    field_simp
  have he : sumSquares (centered f) = sumSquares f - Fintype.card X * m ^ 2 := by
    calc
      _ = ∑ x, (f x ^ 2 - (2 * m) * f x + m ^ 2) := by
        apply Finset.sum_congr rfl
        intro x _
        change (f x - m) ^ 2 = _
        ring
      _ = sumSquares f - (2 * m) * (∑ x, f x) + Fintype.card X * m ^ 2 := by
        simp only [sumSquares, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
          Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ = _ := by rw [← hm]; ring
  rw [he]
  exact sub_le_self _ (by positivity)

theorem walkAverage_centered (step : I → Equiv.Perm X) (f : X → ℝ) (x : X) :
    walkAverage step (centered f) x = walkAverage step f x - (∑ y, f y) / Fintype.card X := by
  have hi : (Fintype.card I : ℝ) ≠ 0 := by exact_mod_cast (Fintype.card_ne_zero : Fintype.card I ≠ 0)
  simp only [walkAverage, centered, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, sub_div]
  congr 1
  field_simp

theorem walk_pairing_eq (step : I → Equiv.Perm X) (f h : X → ℝ) :
    (∑ x, f x * walkAverage step h x) =
      (∑ x, f x) * (∑ x, h x) / Fintype.card X + ∑ x, f x * walkAverage step (centered h) x := by
  simp only [walkAverage_centered, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
  ring

omit [Nonempty I] in
theorem walk_correlation_sq_le (step : I → Equiv.Perm X) {lam : ℝ} (hstep : WalkNormBound step lam)
    (f h : X → ℝ) :
    (∑ x, f x * walkAverage step (centered h) x) ^ 2 ≤ lam ^ 2 * (sumSquares f * sumSquares h) := by
  have hs := (hstep (centered h) (sum_centered h)).trans
    (mul_le_mul_of_nonneg_left (sumSquares_centered_le h) (sq_nonneg lam))
  calc
    _ ≤ sumSquares f * sumSquares (walkAverage step (centered h)) :=
      Finset.sum_mul_sq_le_sq_mul_sq _ f _
    _ ≤ sumSquares f * (lam ^ 2 * sumSquares h) := mul_le_mul_of_nonneg_left hs (sumSquares_nonneg f)
    _ = _ := by ring

omit [Nonempty I] [Nonempty X] in
private theorem sumSquares_of_indicator (f : X → ℝ) (hf : ∀ x, f x = 0 ∨ f x = 1) :
    sumSquares f = ∑ x, f x := by
  apply Finset.sum_congr rfl
  intro x _
  rcases hf x with hx | hx <;> simp [hx]

omit [Fintype I] [Fintype X] [Nonempty I] [Nonempty X] in
private theorem le_of_square_le_of_nonneg_right {a b : ℝ} (hb : 0 ≤ b) (h : a ^ 2 ≤ b ^ 2) : a ≤ b := by
  by_contra! hn
  exact (not_lt_of_ge h) ((sq_lt_sq₀ hb (hb.trans hn.le)).mpr hn)

/-- For one label class and one orientation, count the walk incidences
between the two sets of active addresses. -/
theorem indicator_walk_bound (step : I → Equiv.Perm X) {lam N : ℝ} (hlam : 0 ≤ lam)
    (hstep : WalkNormBound step lam) (f h : X → ℝ)
    (hf : ∀ x, f x = 0 ∨ f x = 1) (hh : ∀ x, h x = 0 ∨ h x = 1)
    (hNf : ∑ x, f x ≤ N) (hNh : ∑ x, h x ≤ N) :
    ∑ x, f x * (∑ i, h (step i x)) ≤
      Fintype.card I * (N / Fintype.card X + lam) * ((∑ x, f x) + ∑ x, h x) / 2 := by
  let u := ∑ x, f x
  let v := ∑ x, h x
  have hu : 0 ≤ u := by
    dsimp only [u]
    rw [← sumSquares_of_indicator f hf]
    exact sumSquares_nonneg f
  have hv : 0 ≤ v := by
    dsimp only [v]
    rw [← sumSquares_of_indicator h hh]
    exact sumSquares_nonneg h
  have hcorr := walk_correlation_sq_le step hstep f h
  rw [sumSquares_of_indicator f hf, sumSquares_of_indicator h hh] at hcorr
  have hsq : lam ^ 2 * (u * v) ≤ (lam * ((u + v) / 2)) ^ 2 := by
    rw [mul_pow]
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg lam)
    nlinarith only [sq_nonneg (u - v)]
  have hnoise : ∑ x, f x * walkAverage step (centered h) x ≤ lam * ((u + v) / 2) :=
    le_of_square_le_of_nonneg_right (by positivity) (hcorr.trans hsq)
  have hmass : u * v ≤ N * ((u + v) / 2) := by
    have h₁ : u * v ≤ N * v := mul_le_mul_of_nonneg_right hNf hv
    have h₂ : u * v ≤ u * N := mul_le_mul_of_nonneg_left hNh hu
    nlinarith only [h₁, h₂]
  have hmean := div_le_div_of_nonneg_right hmass (by positivity : 0 ≤ (Fintype.card X : ℝ))
  calc
    _ = (Fintype.card I : ℝ) * (∑ x, f x * walkAverage step h x) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro x _
      unfold walkAverage
      have hi : (Fintype.card I : ℝ) ≠ 0 := by exact_mod_cast (Fintype.card_ne_zero : Fintype.card I ≠ 0)
      field_simp
    _ ≤ (Fintype.card I : ℝ) * (N * ((u + v) / 2) / Fintype.card X + lam * ((u + v) / 2)) := by
      rw [walk_pairing_eq]
      exact mul_le_mul_of_nonneg_left (add_le_add hmean hnoise) (by positivity)
    _ = _ := by change _ = Fintype.card I * (N / Fintype.card X + lam) * (u + v) / 2; ring

variable {E : Type*} [Fintype E]

/-- The oriented parallel incidences, summed over all fixed labels. The
two orientations each contribute half of the total mass bound. -/
theorem parallel_walk_bound (step : I → Equiv.Perm X) {lam N : ℝ} (hlam : 0 ≤ lam)
    (hstep : WalkNormBound step lam) (f : Bool → E → X → ℝ)
    (hf : ∀ j e x, f j e x = 0 ∨ f j e x = 1) (hN : ∑ j, ∑ e, ∑ x, f j e x ≤ N) :
    ∑ j, ∑ e, ∑ x, f j e x * (∑ i, f (!j) e (step i x)) ≤
      Fintype.card I * (N / Fintype.card X + lam) * (∑ j, ∑ e, ∑ x, f j e x) := by
  have hf0 (j : Bool) (e : E) (x : X) : 0 ≤ f j e x := by
    rcases hf j e x with h | h <;> simp [h]
  have hm (j : Bool) (e : E) : ∑ x, f j e x ≤ N := by
    calc
      _ ≤ ∑ a, ∑ x, f j a x := Finset.single_le_sum
        (fun a _ => Finset.sum_nonneg fun x _ => hf0 j a x) (Finset.mem_univ e)
      _ ≤ ∑ k, ∑ a, ∑ x, f k a x := Finset.single_le_sum
        (fun k _ => Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun x _ => hf0 k a x) (Finset.mem_univ j)
      _ ≤ _ := hN
  have hflip : (∑ j, ∑ e, ∑ x, f (!j) e x) = ∑ j, ∑ e, ∑ x, f j e x :=
    Equiv.sum_comp Equiv.boolNot (fun j => ∑ e, ∑ x, f j e x)
  calc
    _ ≤ ∑ j, ∑ e, Fintype.card I * (N / Fintype.card X + lam) *
        ((∑ x, f j e x) + ∑ x, f (!j) e x) / 2 := by
      exact Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun e _ =>
        indicator_walk_bound step hlam hstep (f j e) (f (!j) e) (hf j e) (hf (!j) e) (hm j e) (hm (!j) e)
    _ = _ := by
      simp only [← Finset.sum_div, ← Finset.mul_sum, Finset.sum_add_distrib, hflip]
      ring

variable {V J : Type*} [Fintype V] [Fintype J] [Nonempty J]

omit [Nonempty I] in
private theorem sum_centered_walk_sq_le (step : I → Equiv.Perm X) {lam : ℝ}
    (hstep : WalkNormBound step lam) (opp : Equiv.Perm V) (f : V → X → ℝ) :
    ∑ v, sumSquares (walkAverage step (centered (f (opp v)))) ≤ lam ^ 2 * ∑ v, sumSquares (f v) := by
  calc
    _ ≤ ∑ v, lam ^ 2 * sumSquares (f (opp v)) := by
      apply Finset.sum_le_sum
      intro v _
      exact (hstep (centered (f (opp v))) (sum_centered _)).trans
        (mul_le_mul_of_nonneg_left (sumSquares_centered_le _) (sq_nonneg lam))
    _ = _ := by rw [← Finset.mul_sum, Equiv.sum_comp opp (fun v => sumSquares (f v))]

/-- Weighted mixing of the two opposite sides. Each class has at most
`N` active lines in its two source classes combined, and all classes
together have `2 * N` incident lines. -/
theorem weighted_opposite_walk_bound
    (step₁ : I → Equiv.Perm X) (step₂ : J → Equiv.Perm X) (opp₁ opp₂ : Equiv.Perm V)
    (c r : V → X → ℝ) {lam D N : ℝ} (hlam : 0 ≤ lam) (hD : 0 ≤ D) (hN : 0 ≤ N)
    (hw₁ : WalkNormBound step₁ lam) (hw₂ : WalkNormBound step₂ lam)
    (hc : ∀ v x, 0 ≤ c v x ∧ c v x ≤ D) (hr : ∀ v x, 0 ≤ r v x ∧ r v x ≤ D)
    (htotal : ∑ v, ∑ x, (c v x + r v x) = 2 * N)
    (hsource : ∀ v, (∑ x, c (opp₁ v) x) + ∑ x, r (opp₂ v) x ≤ N) :
    ∑ v, ∑ x, (c v x + r v x) * (walkAverage step₁ (c (opp₁ v)) x + walkAverage step₂ (r (opp₂ v)) x) ≤
      2 * N ^ 2 / Fintype.card X + 4 * lam * D * N := by
  let t (v : V) (x : X) := c v x + r v x
  have htn : ∑ v, ∑ x, t v x = 2 * N := htotal
  have ht₀ (v : V) (x : X) : 0 ≤ t v x := add_nonneg (hc v x).1 (hr v x).1
  have htD (v : V) (x : X) : t v x ≤ 2 * D := by
    simpa only [t, two_mul] using add_le_add (hc v x).2 (hr v x).2
  have htSq : ∑ v, sumSquares (t v) ≤ 4 * D * N := by
    calc
      _ ≤ ∑ v, ∑ x, (2 * D) * t v x := by
        apply Finset.sum_le_sum
        intro v _
        apply Finset.sum_le_sum
        intro x _
        simpa only [pow_two] using mul_le_mul_of_nonneg_right (htD v x) (ht₀ v x)
      _ = _ := by simp only [← Finset.mul_sum, htn]; ring
  have hcSq : ∑ v, (sumSquares (c v) + sumSquares (r v)) ≤ 2 * D * N := by
    calc
      _ ≤ ∑ v, ∑ x, D * t v x := by
        simp only [sumSquares, ← Finset.sum_add_distrib]
        apply Finset.sum_le_sum
        intro v _
        apply Finset.sum_le_sum
        intro x _
        simpa only [pow_two, t, mul_add] using add_le_add
          (mul_le_mul_of_nonneg_right (hc v x).2 (hc v x).1)
          (mul_le_mul_of_nonneg_right (hr v x).2 (hr v x).1)
      _ = _ := by simp only [← Finset.mul_sum, htn]; ring
  let f : (V × X) ⊕ (V × X) → ℝ := Sum.elim (fun p => t p.1 p.2) (fun p => t p.1 p.2)
  let z : (V × X) ⊕ (V × X) → ℝ := Sum.elim
    (fun p => walkAverage step₁ (centered (c (opp₁ p.1))) p.2)
    (fun p => walkAverage step₂ (centered (r (opp₂ p.1))) p.2)
  have hfSq : sumSquares f = 2 * ∑ v, sumSquares (t v) := by
    simp only [sumSquares, f, Fintype.sum_sum_type, Fintype.sum_prod_type, Sum.elim_inl, Sum.elim_inr, two_mul]
  have hzSq : sumSquares z ≤ lam ^ 2 * ∑ v, (sumSquares (c v) + sumSquares (r v)) := by
    calc
      _ = (∑ v, sumSquares (walkAverage step₁ (centered (c (opp₁ v))))) +
          ∑ v, sumSquares (walkAverage step₂ (centered (r (opp₂ v)))) := by
        simp only [sumSquares, z, Fintype.sum_sum_type, Fintype.sum_prod_type, Sum.elim_inl, Sum.elim_inr]
      _ ≤ _ := by
        rw [Finset.sum_add_distrib, mul_add]
        exact add_le_add (sum_centered_walk_sq_le step₁ hw₁ opp₁ c) (sum_centered_walk_sq_le step₂ hw₂ opp₂ r)
  have hcorrSq : (∑ w, f w * z w) ^ 2 ≤ (4 * lam * D * N) ^ 2 := by
    calc
      _ ≤ sumSquares f * sumSquares z := Finset.sum_mul_sq_le_sq_mul_sq _ f z
      _ ≤ (2 * (4 * D * N)) * (lam ^ 2 * (2 * D * N)) := by
        apply mul_le_mul _ _ (sumSquares_nonneg z) (by positivity)
        · rw [hfSq]
          exact mul_le_mul_of_nonneg_left htSq (by norm_num)
        · exact hzSq.trans (mul_le_mul_of_nonneg_left hcSq (sq_nonneg lam))
      _ = _ := by ring
  have hcorr : ∑ w, f w * z w ≤ 4 * lam * D * N :=
    le_of_square_le_of_nonneg_right (by positivity) hcorrSq
  let meanTerm (v : V) :=
    (∑ x, t v x) * ((∑ x, c (opp₁ v) x) + ∑ x, r (opp₂ v) x) / Fintype.card X
  have hmean : ∑ v, meanTerm v ≤ 2 * N ^ 2 / Fintype.card X := by
    calc
      _ ≤ ∑ v, (∑ x, t v x) * N / Fintype.card X := by
        apply Finset.sum_le_sum
        intro v _
        exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (hsource v)
          (Finset.sum_nonneg fun x _ => ht₀ v x)) (by positivity)
      _ = _ := by simp only [← Finset.sum_div, ← Finset.sum_mul, htn]; ring
  have hvertex (v : V) :
      ∑ x, t v x * (walkAverage step₁ (c (opp₁ v)) x + walkAverage step₂ (r (opp₂ v)) x) =
        meanTerm v + ((∑ x, t v x * walkAverage step₁ (centered (c (opp₁ v))) x) +
          ∑ x, t v x * walkAverage step₂ (centered (r (opp₂ v))) x) := by
    simp only [meanTerm, mul_add, Finset.sum_add_distrib]
    rw [walk_pairing_eq step₁ (t v) (c (opp₁ v)), walk_pairing_eq step₂ (t v) (r (opp₂ v))]
    ring
  change (∑ v, ∑ x, t v x * (walkAverage step₁ (c (opp₁ v)) x + walkAverage step₂ (r (opp₂ v)) x)) ≤ _
  simp only [hvertex, Finset.sum_add_distrib]
  have hz : (∑ w, f w * z w) = (∑ v, ∑ x, t v x * walkAverage step₁ (centered (c (opp₁ v))) x) +
      ∑ v, ∑ x, t v x * walkAverage step₂ (centered (r (opp₂ v))) x := by
    simp only [f, z, Fintype.sum_sum_type, Fintype.sum_prod_type, Sum.elim_inl, Sum.elim_inr]
  rw [← hz]
  exact add_le_add hmean hcorr

end

end QLDPCEncoding
