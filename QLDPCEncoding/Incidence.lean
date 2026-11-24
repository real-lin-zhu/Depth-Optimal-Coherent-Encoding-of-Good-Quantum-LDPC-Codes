import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Distance and recovery estimates

The two walk-mixing estimates are inputs to the finite summation in
Appendix A. The downstream estimates retain the manuscript's constants.
-/

namespace QLDPCEncoding

open scoped BigOperators

noncomputable section

def spectralMargin (x lam : ℝ) : ℝ := x ^ 2 - (x + 4) * lam

def quadraticCoefficient (x Δ : ℝ) : ℝ := x + 2 / Δ

def relativeDistanceBound (ρ Δ lam : ℝ) : ℝ :=
  (ρ / (2 * Δ)) * (spectralMargin ρ lam / quadraticCoefficient ρ Δ)

/-- The charged incidence estimate, with the two walk estimates exposed
as separate hypotheses. The incidence matrix records the labelled edges. -/
theorem incidence_estimate
    {Edge Vertex : Type*} [Fintype Edge] [Fintype Vertex]
    (inc : Edge → Vertex → ℝ) (t o w : Vertex → ℝ) (p u : Edge → ℝ)
    {x Δ g lam : ℝ} (hx : 0 < x) (hΔ : 0 < Δ) (hg : 0 < g)
    (hdeg : ∀ v, ∑ e, inc e v = t v) (ht : ∀ v, 0 ≤ t v)
    (hedge : ∀ e, x * Δ ≤ p e + (∑ v, inc e v * t v) + u e)
    (hvertex : ∀ v, x * Δ * t v ≤ o v + w v)
    (hmix₁ : ∑ e, p e ≤ Δ * (Fintype.card Edge / g + lam) * Fintype.card Edge)
    (hmix₂ : ∑ v, t v * o v ≤
      2 * Δ * (Fintype.card Edge : ℝ) ^ 2 / g + 4 * lam * Δ ^ 2 * Fintype.card Edge) :
    spectralMargin x lam * Fintype.card Edge ≤
      quadraticCoefficient x Δ * (Fintype.card Edge : ℝ) ^ 2 / g +
        (x / Δ) * (∑ e, u e) + (∑ v, t v * w v) / Δ ^ 2 := by
  have he := Finset.sum_le_sum (s := Finset.univ) (fun e _ =>
    mul_le_mul_of_nonneg_left (hedge e) (mul_nonneg hx.le hΔ.le))
  have hv := Finset.sum_le_sum (s := Finset.univ) (fun v _ =>
    mul_le_mul_of_nonneg_left (hvertex v) (ht v))
  have hc : (∑ e, ∑ v, inc e v * t v) = ∑ v, t v * t v := by
    rw [Finset.sum_comm]
    simp_rw [← Finset.sum_mul, hdeg]
  simp only [← Finset.mul_sum] at he
  simp only [Finset.sum_add_distrib, hc, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul] at he
  simp only [mul_add, Finset.sum_add_distrib] at hv
  have hv' : x * Δ * (∑ v, t v * t v) ≤ (∑ v, t v * o v) + ∑ v, t v * w v := by
    calc
      _ = ∑ v, t v * (x * Δ * t v) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro v _
        ring
      _ ≤ _ := hv
  have hp := mul_le_mul_of_nonneg_left hmix₁ (mul_nonneg hx.le hΔ.le)
  have hh : (x * Δ) ^ 2 * Fintype.card Edge ≤
      x * Δ * (Δ * (Fintype.card Edge / g + lam) * Fintype.card Edge) +
      (2 * Δ * (Fintype.card Edge : ℝ) ^ 2 / g + 4 * lam * Δ ^ 2 * Fintype.card Edge) +
      x * Δ * (∑ e, u e) + ∑ v, t v * w v := by
    nlinarith only [he, hv', hp, hmix₂]
  apply le_of_mul_le_mul_left ?_ (pow_pos hΔ 2)
  unfold spectralMargin quadraticCoefficient
  linear_combination (norm := (field_simp [hΔ.ne', hg.ne']; ring_nf; norm_num)) hh

/-- The exact constant in equation (4.1), once the nonzero minimum-line
representative and its charge-free incidence estimate are available. -/
theorem relative_distance_of_minimum_lines {ρ Δ lam g N d : ℝ}
    (hρ : 0 < ρ) (hΔ : 0 < Δ) (hg : 0 < g) (hN : 0 < N)
    (hcount : N ≤ 2 * d / (ρ * Δ))
    (hinc : spectralMargin ρ lam * N ≤ quadraticCoefficient ρ Δ * N ^ 2 / g) :
    relativeDistanceBound ρ Δ lam ≤ d / (Δ ^ 2 * g) := by
  have hA : 0 < quadraticCoefficient ρ Δ := by
    unfold quadraticCoefficient
    positivity
  have hratio : spectralMargin ρ lam / quadraticCoefficient ρ Δ ≤ N / g := by
    apply (div_le_iff₀ hA).2
    apply le_of_mul_le_mul_right ?_ hN
    calc
      _ ≤ quadraticCoefficient ρ Δ * N ^ 2 / g := hinc
      _ = _ := by ring
  unfold relativeDistanceBound
  calc
    _ ≤ (ρ / (2 * Δ)) * (N / g) :=
      mul_le_mul_of_nonneg_left hratio (by positivity)
    _ ≤ (ρ / (2 * Δ)) * ((2 * d / (ρ * Δ)) / g) :=
      mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hcount hg.le) (by positivity)
    _ = _ := by field_simp

/-- The stopping estimate gives the residual coefficient of Theorem E.1. -/
theorem sequential_residual_bound {Δ γ A C g N noise faults residual : ℝ}
    (hΔ : 0 < Δ) (hγ : 0 < γ) (hg : 0 < g) (hA : 0 < A)
    (hC : 0 ≤ C) (hN : 0 ≤ N)
    (hbudget : N ≤ γ * g / (2 * A))
    (hstop : γ * N ≤ A * N ^ 2 / g + C * noise / Δ)
    (hnoise : noise ≤ Δ ^ 2 * faults)
    (hread : residual ≤ Δ ^ 2 * faults + Δ * N) :
    residual ≤ Δ ^ 2 * (1 + 2 * C / γ) * faults := by
  have hq : A * N ^ 2 / g ≤ γ * N / 2 := by
    have h := (le_div_iff₀ (mul_pos (by norm_num) hA)).mp hbudget
    have hm := mul_le_mul_of_nonneg_right h hN
    apply (div_le_div_iff₀ hg (by norm_num : (0 : ℝ) < 2)).2
    nlinarith only [hm]
  have hn : C * noise / Δ ≤ C * (Δ ^ 2 * faults) / Δ :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hnoise hC) hΔ.le
  have hN' : N ≤ 2 * C * (Δ ^ 2 * faults) / (Δ * γ) := by
    have h := hstop.trans (add_le_add hq hn)
    apply (le_div_iff₀ (mul_pos hΔ hγ)).2
    have hm := mul_le_mul_of_nonneg_left h hΔ.le
    have hc : Δ * (C * (Δ ^ 2 * faults) / Δ) = C * (Δ ^ 2 * faults) := by
      field_simp
    rw [mul_add, hc] at hm
    nlinarith only [hm]
  calc
    _ ≤ Δ ^ 2 * faults + Δ * N := hread
    _ ≤ Δ ^ 2 * faults + Δ * (2 * C * (Δ ^ 2 * faults) / (Δ * γ)) :=
      add_le_add_right (mul_le_mul_of_nonneg_left hN' hΔ.le) _
    _ = _ := by field_simp

end

end QLDPCEncoding
