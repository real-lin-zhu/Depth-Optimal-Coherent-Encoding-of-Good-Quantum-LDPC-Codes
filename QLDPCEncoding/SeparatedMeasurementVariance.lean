import QLDPCEncoding.CSSMeasurementSpread

/-!
# A variance witness for separated measurement events

Distance to one event is a Hamming-Lipschitz function. A fixed amount
of probability lies far from its mean whenever two constant-mass
events are Hamming separated.
-/

namespace QLDPCEncoding

open QEC.Coding

noncomputable section

variable {I : Type} [Fintype I] [DecidableEq I]

def measurementMean (p observable : Bits I → ℝ) : ℝ := ∑ w, p w * observable w

def measurementVariance (p observable : Bits I → ℝ) : ℝ :=
  ∑ w, p w * (observable w - measurementMean p observable) ^ 2

theorem exists_lipschitz_variance_of_separated_measurement (p : Bits I → ℝ) (hp : ∀ w, 0 ≤ p w)
    {radius : ℝ} (hr : 0 ≤ radius) (h : hasSeparatedBornEvents p radius) :
    ∃ observable : Bits I → ℝ,
      (∀ x y, |observable x - observable y| ≤ (HammingWeight (x + y) : ℝ)) ∧
      radius ^ 2 / 64 ≤ measurementVariance p observable := by
  classical
  obtain ⟨U, V, hU, hV, hUV⟩ := h
  have hne : U.Nonempty := by
    by_contra hu
    rw [Finset.not_nonempty_iff_eq_empty.mp hu, Finset.sum_empty] at hU
    norm_num at hU
  let nearest (w : Bits I) := Classical.choose (U.exists_min_image (fun u => HammingWeight (w + u)) hne)
  have hnear (w : Bits I) := Classical.choose_spec (U.exists_min_image (fun u => HammingWeight (w + u)) hne)
  let observable (w : Bits I) := (HammingWeight (w + nearest w) : ℝ)
  have hmin (w u : Bits I) (hu : u ∈ U) : observable w ≤ HammingWeight (w + u) := by
    dsimp only [observable, nearest]
    exact_mod_cast (hnear w).2 u hu
  have hzero (w : Bits I) (hw : w ∈ U) : observable w = 0 := by
    have h := hmin w w hw
    rw [binary_add_self, HammingWeight_zero, Nat.cast_zero] at h
    exact le_antisymm h (Nat.cast_nonneg _)
  have hfar (w : Bits I) (hw : w ∈ V) : radius < observable w := by
    simpa only [observable, add_comm w (nearest w)] using hUV (nearest w) (hnear w).1 w hw
  have hdist (x y : Bits I) : observable x ≤ (HammingWeight (x + y) : ℝ) + observable y := by
    have htriangle : HammingWeight (x + nearest y) ≤ HammingWeight (x + y) + HammingWeight (y + nearest y) := by
      rw [show x + nearest y = (x + y) + (y + nearest y) by
        rw [add_assoc x, ← add_assoc y, binary_add_self, zero_add]]
      exact HammingWeight_add_le _ _
    exact (hmin x (nearest y) (hnear y).1).trans (by
      dsimp only [observable]
      exact_mod_cast htriangle)
  refine ⟨observable, ?_, ?_⟩
  · intro x y
    have hxy := hdist x y
    have hyx := hdist y x
    rw [add_comm y x] at hyx
    exact abs_le.mpr ⟨by linarith only [hyx], by linarith only [hxy]⟩
  let mean := measurementMean p observable
  have lower (W : Finset (Bits I)) (hW : (1 : ℝ) / 16 ≤ ∑ w ∈ W, p w)
      (hgap : ∀ w ∈ W, radius / 2 ≤ |observable w - mean|) : radius ^ 2 / 64 ≤ measurementVariance p observable := by
    calc
      _ = (1 / 16 : ℝ) * (radius / 2) ^ 2 := by ring
      _ ≤ (∑ w ∈ W, p w) * (radius / 2) ^ 2 := mul_le_mul_of_nonneg_right hW (sq_nonneg _)
      _ ≤ ∑ w ∈ W, p w * (observable w - mean) ^ 2 := by
        rw [Finset.sum_mul]
        apply Finset.sum_le_sum
        intro w hw
        apply mul_le_mul_of_nonneg_left _ (hp w)
        rw [← sq_abs (observable w - mean)]
        exact (sq_le_sq₀ (by positivity) (abs_nonneg _)).mpr (hgap w hw)
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun w _ _ =>
        mul_nonneg (hp w) (sq_nonneg _)
  by_cases hmean : radius / 2 ≤ mean
  · apply lower U hU
    intro u hu
    rw [hzero u hu, zero_sub, abs_neg, abs_of_nonneg (hmean.trans' (by positivity))]
    exact hmean
  · apply lower V hV
    intro v hv
    have h := hfar v hv
    exact (show radius / 2 ≤ observable v - mean by linarith only [h, lt_of_not_ge hmean]).trans (le_abs_self _)

end

end QLDPCEncoding
