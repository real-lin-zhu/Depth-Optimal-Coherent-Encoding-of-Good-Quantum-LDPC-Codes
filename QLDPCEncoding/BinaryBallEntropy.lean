import QLDPCEncoding.LocalHammingBall
import Mathlib.Analysis.SpecialFunctions.BinaryEntropy

/-!
# Entropy bound for the strict binary Hamming ball
-/

namespace QLDPCEncoding

open QEC.Coding QEC.Coding.QuantumTanner

noncomputable section

variable {I : Type*} [Fintype I]

/-- Lean-QECert's exact binary count and a Bernoulli weight give the
entropy bound with the strict real-valued radius in the manuscript. -/
theorem card_binaryLowWeightWords_le_binEntropy {η : ℝ} (hη : 0 < η) (hHalf : η ≤ 1 / 2) :
    (Nat.card {x : Bits I // HammingWeight x < ⌈η * Fintype.card I⌉₊} : ℝ) ≤
      Real.exp (Real.binEntropy η * Fintype.card I) := by
  classical
  let n := Fintype.card I
  let d := ⌈η * n⌉₊
  let t := η / (1 - η)
  have hDen : 0 < 1 - η := by linarith
  have ht : 0 < t := div_pos hη hDen
  have ht1 : t ≤ 1 := (div_le_iff₀ hDen).mpr (by linarith)
  have hlog : Real.log t ≤ 0 := Real.log_nonpos ht.le ht1
  have hd : d ≤ n := Nat.ceil_le.mpr (by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right (show η ≤ 1 by linarith) (Nat.cast_nonneg n))
  let scale := Real.exp (η * n * Real.log t)
  have hScale : 0 < scale := Real.exp_pos _
  have hCount : (Nat.card {x : Bits I // HammingWeight x < d} : ℝ) * scale ≤ (t + 1) ^ n := by
    change (Nat.card (BinaryLowWeightWords I d) : ℝ) * scale ≤ _
    rw [Nat.card_eq_fintype_card, card_binaryLowWeightWords]
    push_cast
    rw [Finset.sum_mul]
    calc
      _ ≤ ∑ k ∈ Finset.range d, (n.choose k : ℝ) * t ^ k := by
        apply Finset.sum_le_sum
        intro k hk
        have hkr : (k : ℝ) < η * n := Nat.lt_ceil.mp (Finset.mem_range.mp hk)
        have h := Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_right hkr.le hlog)
        rw [Real.exp_nat_mul, Real.exp_log ht] at h
        exact mul_le_mul_of_nonneg_left h (by positivity)
      _ ≤ ∑ k ∈ Finset.range (n + 1), (n.choose k : ℝ) * t ^ k :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (hd.trans (Nat.le_succ _))) (fun _ _ _ => by positivity)
      _ = _ := by rw [add_pow]; simp only [one_pow, one_mul, mul_comm]
  have hT : t + 1 = (1 - η)⁻¹ := by
    dsimp only [t]
    field_simp [hDen.ne']
    ring
  have hEntropy : Real.log (t + 1) - η * Real.log t = Real.binEntropy η := by
    rw [hT, Real.log_inv]
    change -Real.log (1 - η) - η * Real.log (η / (1 - η)) = _
    rw [Real.log_div hη.ne' hDen.ne', Real.binEntropy, Real.log_inv, Real.log_inv]
    ring
  change (Nat.card {x : Bits I // HammingWeight x < d} : ℝ) ≤ _
  calc
    _ ≤ (t + 1) ^ n / scale := (le_div_iff₀ hScale).mpr hCount
    _ = Real.exp (Real.binEntropy η * n) := by
      have hTpos : 0 < t + 1 := by positivity
      unfold scale
      rw [← Real.exp_log hTpos, ← Real.exp_nat_mul, ← Real.exp_sub]
      congr 1
      rw [← hEntropy]
      ring

/-- Fix a positive distance target whose binary entropy in bits is
below one eighth, with room to spare for the rank test. -/
theorem exists_diagonalLocalRadius :
    ∃ η : ℝ, 0 < η ∧ η ≤ 1 / 2 ∧ Real.binEntropy η < Real.log 2 / 8 := by
  have hPos : 0 < Real.log 2 / 8 := by positivity
  obtain ⟨r, hr, h⟩ := Metric.continuousAt_iff.mp (Real.binEntropy_continuous.continuousAt (x := 0)) _ hPos
  let η := min (r / 2) (1 / 4)
  have hη : 0 < η := lt_min (half_pos hr) (by norm_num)
  have hηr : η < r := (min_le_left _ _).trans_lt (by linarith)
  have he : dist η 0 < r := by simpa only [Real.dist_eq, sub_zero, abs_of_pos hη] using hηr
  have hOut := h he
  refine ⟨η, hη, (min_le_right _ _).trans (by norm_num), ?_⟩
  rw [Real.binEntropy_zero, Real.dist_eq, sub_zero] at hOut
  exact (le_abs_self _).trans_lt hOut

end

end QLDPCEncoding
