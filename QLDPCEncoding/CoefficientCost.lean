import QLDPCEncoding.TailBound
import Mathlib.Tactic.Ring

namespace QLDPCEncoding.TailEvaluation
open Finset Real

/-- Equation E.9. All tasks can use the same denominator m even
when earlier residual steps have deleted different variables. -/
theorem coefficientFraction {I : Type} (S : Finset I) (T : Finset (Finset I))
    (m D : ℝ) (hd : 0 < (S.card : ℝ)) (hm : (S.card : ℝ) ≤ m)
    (hD : 0 ≤ D) (ht : T ⊆ S.powerset)
    (gap : ∀ a ∈ T, (a.card : ℝ) ≤ S.card / 2 - D / 2) :
    (T.card : ℝ) ≤ 2 ^ S.card * Real.exp (-2 * (D/2)^2 / m) := by
  refine (tail S (D/2) (by positivity) hd T ht 1 (by norm_num)
    (fun a ha => by linarith [gap a ha])).trans ?_
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply Real.exp_le_exp.mpr
  rw [neg_mul,neg_div,neg_div,neg_le_neg_iff]
  exact div_le_div_of_nonneg_left (by positivity) hd hm

/-- A concrete threshold for absorbing a fixed polynomial in E.10. -/
theorem coefficientOverhead (m D L c : ℝ) (k : ℕ)
    (hm : 1 ≤ m) (hc : 0 < c) (hl : 1 ≤ L) (hlog : Real.log m ≤ L)
    (hk : (k : ℝ) + 1 ≤ L) (hconst : Real.log c ≤ L)
    (hD : 128 * Real.sqrt m * L ≤ D) :
    c * m ^ k * Real.exp (-2 * (D/2)^2 / m) ≤ 2 * (D/(16*m)) := by
  have hp : 0 < m := by linarith
  have h1 : 1 ≤ Real.sqrt m := by simpa using Real.sqrt_le_sqrt hm
  have h8 : 8 ≤ D := by nlinarith
  have hsq := pow_le_pow_left₀ (by positivity : 0 ≤ 128 * Real.sqrt m * L) hD 2
  rw [mul_pow,mul_pow,Real.sq_sqrt hp.le] at hsq
  have h : Real.log c + ((k+1 : ℕ) : ℝ) * Real.log m ≤ 2 * (D/2)^2 / m := by
    calc
      _ ≤ 2 * L^2 := by
        push_cast
        nlinarith [mul_le_mul_of_nonneg_left hlog (show 0 ≤ (k : ℝ) + 1 by positivity)]
      _ ≤ _ := by
        rw [le_div_iff₀ hp]
        nlinarith [mul_nonneg hp.le (sq_nonneg L)]
  have ha := absorb m c (D/2) (k+1) hm hc h
  rw [pow_succ] at ha
  apply le_of_mul_le_mul_right _ hp
  rw [show 2 * (D/(16*m)) * m = D/8 by field_simp; ring]
  linarith

/-- Sum the per-coefficient gate or scratch charges over all levels.
The index j refers to a level, and t to a task at that level. -/
theorem coefficientCost {I A : Type} (tasks : ℕ → Finset A)
    (vars : A → Finset I) (support : A → Finset (Finset I))
    (charge : A → ℝ) (m D L c q : ℝ) (k n : ℕ)
    (hm : 1 ≤ m) (hc : 0 < c) (hl : 1 ≤ L) (hlog : Real.log m ≤ L)
    (hk : (k : ℝ) + 1 ≤ L) (hconst : Real.log c ≤ L)
    (hD : 128 * Real.sqrt m * L ≤ D)
    (dim : ∀ t, 0 < ((vars t).card : ℝ) ∧ ((vars t).card : ℝ) ≤ m)
    (valid : ∀ t, support t ⊆ (vars t).powerset)
    (gap : ∀ t a, a ∈ support t → (a.card : ℝ) ≤ (vars t).card / 2 - D/2)
    (poly : ∀ t, charge t ≤ c * m^k * (support t).card) :
    let V := fun j => ∑ t ∈ tasks j, (2 : ℝ) ^ (vars t).card
    V 0 ≤ q → (∀ j, V (j+1) ≤ (1 - 2*(D/(16*m))) * V j) →
    ∑ j ∈ range n, ∑ t ∈ tasks j, charge t ≤ q := by
  intro V h0 step
  have h := coefficientOverhead m D L c k hm hc hl hlog hk hconst hD
  have hpos : 0 ≤ D := le_trans (by positivity) hD
  apply le_trans _ (volume V q (D/(16*m)) h0 (fun j => by unfold V; positivity) step n)
  rw [mul_sum]
  apply sum_le_sum
  intro j _
  unfold V
  rw [mul_sum]
  apply sum_le_sum
  intro t _
  have hf := coefficientFraction (vars t) (support t) m D (dim t).1
    (dim t).2 hpos (valid t) (gap t)
  apply (poly t).trans
  apply (mul_le_mul_of_nonneg_left hf (by positivity : 0 ≤ c * m^k)).trans
  rw [mul_comm ((2 : ℝ) ^ (vars t).card),← mul_assoc]
  exact mul_le_mul_of_nonneg_right h (by positivity)

/-- Equation E.7 counts every residual variable omission, including
the final prospective child, and also bounds the coefficient depth. -/
theorem pathBudget (m D L : ℝ) (hm : 1 ≤ m) (hl : 1 ≤ L)
    (hD : 128 * Real.sqrt m * L ≤ D) (hmax : D ≤ m/2) :
    let δ := D / (16*m)
    let J := ⌈4*L/δ⌉₊
    3*L + (J : ℝ)*(10*L + 1) ≤ D ∧ ((J : ℝ) + 1)*L ≤ m := by
  intro δ J
  have hp : 0 < m := by linarith
  have h1 : 1 ≤ Real.sqrt m := by simpa using Real.sqrt_le_sqrt hm
  have hlarge : 128 * L ≤ D := by nlinarith
  have hd : 0 < D := by linarith
  have hδ : 0 < δ := by unfold δ; positivity
  have hj : (J : ℝ) ≤ 64*m*L/D + 1 := by
    apply (Nat.ceil_lt_add_one (by positivity : 0 ≤ 4*L/δ)).le.trans
    unfold δ
    exact le_of_eq (by field_simp; ring)
  have hsq := pow_le_pow_left₀ (by positivity : 0 ≤ 128 * Real.sqrt m * L) hD 2
  rw [mul_pow,mul_pow,Real.sq_sqrt hp.le] at hsq
  have h : 3*L + (J : ℝ)*(10*L + 1) ≤ D := by
    calc
      _ ≤ 3*L + (64*m*L/D + 1)*(11*L) := by
        exact add_le_add le_rfl (mul_le_mul hj (by linarith) (by positivity) (by positivity))
      _ ≤ _ := by
        field_simp
        nlinarith [mul_le_mul_of_nonneg_right hlarge hd.le,
          mul_nonneg hp.le (sq_nonneg L)]
  exact ⟨h,by nlinarith [show 0 ≤ (J : ℝ)*L by positivity]⟩

theorem remainingGap (m D L j J d k : ℝ) (hl : 1 ≤ L) (hj : j ≤ J)
    (budget : 3*L + J*(10*L+1) ≤ D) (hmax : D ≤ m/2)
    (loss : m - d ≤ 3*L + j*(10*L+1)) (cap : k ≤ m/2-D) :
    m/2 ≤ d ∧ k ≤ d/2-D/2 := by
  have : m-d ≤ D := loss.trans ((add_le_add le_rfl
    (mul_le_mul_of_nonneg_right hj (by positivity))).trans budget)
  constructor <;> linarith

/-- With at most m levels and m classes per level, the two terms
in E.8 together cost at most twice q/m⁵ in direct table volume. -/
theorem leafFraction (m L δ : ℝ) (w J : ℕ) (hm : 1 ≤ m)
    (hw : (w : ℝ)+1 ≤ m) (hj : (J : ℝ) ≤ m) (hp : m^10 ≤ (2 : ℝ)^w)
    (hlog : Real.log m ≤ L) (hδ : 4*L ≤ δ*J) :
    (J : ℝ) * (((w : ℝ)+1)*m^3/2^w) + Real.exp (-2*δ*J) ≤ 2/m^5 := by
  have h : 0 < m := by linarith
  have he : Real.exp (-2*δ*J) ≤ 1 / m^5 := by
    rw [one_div,← Real.exp_log h,← Real.exp_nat_mul,← Real.exp_neg]
    apply Real.exp_le_exp.mpr
    norm_num
    linarith [Real.log_nonneg hm]
  have hf : (J : ℝ) * (((w : ℝ)+1)*m^3/2^w) ≤ 1/m^5 := by
    calc
      _ ≤ m * (m*m^3/m^10) := by
        exact mul_le_mul hj ((div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_right hw (show 0 ≤ m^3 by positivity))
          (show 0 ≤ (2 : ℝ)^w by positivity)).trans
            (div_le_div_of_nonneg_left (by positivity) (by positivity) hp)) (by positivity) (by positivity)
      _ = _ := by field_simp
  exact (add_le_add hf he).trans_eq (by ring)

end QLDPCEncoding.TailEvaluation
