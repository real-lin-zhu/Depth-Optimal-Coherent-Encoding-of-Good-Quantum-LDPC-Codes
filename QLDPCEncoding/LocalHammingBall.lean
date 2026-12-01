import QLDPCEncoding.Algebra
import QEC.Coding.QuantumTanner.Goodness

/-!
# A uniform small-radius Hamming-ball bound

The exact binary ball count from Lean-QECert gives an exponential
bound at any desired exponent per coordinate by reducing the radius.
-/

namespace QLDPCEncoding

open QEC.Coding QEC.Coding.QuantumTanner

noncomputable section

variable {I : Type*} [Fintype I]

/-- The weighted binomial sum bounds the binary Hamming ball. -/
theorem card_hammingBall_mul_pow_le_exp (w : ℕ) (hw : w ≤ Fintype.card I)
    (t : ℝ) (ht : 0 ≤ t) (h1 : t ≤ 1) :
    (Nat.card {x : Bits I // HammingWeight x ≤ w} : ℝ) * t ^ w ≤
      Real.exp (t * Fintype.card I) := by
  classical
  let n := Fintype.card I
  let e : {x : Bits I // HammingWeight x ≤ w} ≃ BinaryLowWeightWords I (w + 1) :=
    Equiv.subtypeEquivRight (fun _ => Nat.lt_succ_iff.symm)
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, card_binaryLowWeightWords]
  push_cast
  calc
    _ = ∑ k ∈ Finset.range (w + 1), (n.choose k : ℝ) * t ^ w := by rw [Finset.sum_mul]
    _ ≤ ∑ k ∈ Finset.range (w + 1), (n.choose k : ℝ) * t ^ k := by
      apply Finset.sum_le_sum
      intro k hk
      exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one ht h1 (Nat.le_of_lt_succ (Finset.mem_range.mp hk)))
        (by positivity)
    _ ≤ ∑ k ∈ Finset.range (n + 1), (n.choose k : ℝ) * t ^ k :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.succ_le_succ hw)) (fun _ _ _ => by positivity)
    _ = (t + 1) ^ n := by
      rw [add_pow]
      simp only [one_pow, mul_one, mul_comm]
    _ ≤ Real.exp t ^ n := pow_le_pow_left₀ (by positivity) (Real.add_one_le_exp t) _
    _ = _ := by rw [← Real.exp_nat_mul, mul_comm]

/-- For every positive target exponent per coordinate there is a
positive relative radius which works for every block length. -/
theorem exists_pos_card_hammingBall_le_exp (epsilon : ℝ) (he : 0 < epsilon) :
    ∃ alpha : ℝ, 0 < alpha ∧ alpha ≤ 1 ∧ ∀ (I : Type*) [Fintype I] (w : ℕ),
      (w : ℝ) ≤ alpha * Fintype.card I →
      (Nat.card {x : Bits I // HammingWeight x ≤ w} : ℝ) ≤ Real.exp (epsilon * Fintype.card I) := by
  let t : ℝ := min (1 / 2) (epsilon / 2)
  have ht : 0 < t := lt_min (by norm_num) (by positivity)
  have ht1 : t ≤ 1 := (min_le_left _ _).trans (by norm_num)
  have hte : t ≤ epsilon / 2 := min_le_right _ _
  let alpha : ℝ := min 1 (t * (epsilon / 2))
  refine ⟨alpha, lt_min (by norm_num) (by positivity), min_le_left _ _, ?_⟩
  intro I _ w hw
  have hA : alpha ≤ t * (epsilon / 2) := min_le_right _ _
  have hA1 : alpha ≤ 1 := min_le_left _ _
  have hwn : w ≤ Fintype.card I := by
    have h := hw.trans (mul_le_mul_of_nonneg_right hA1 (Nat.cast_nonneg _))
    rw [one_mul] at h
    exact_mod_cast h
  have hlog : -Real.log t ≤ t⁻¹ := by
    rw [← Real.log_inv]
    exact (Real.log_le_sub_one_of_pos (inv_pos.mpr ht)).trans (sub_le_self _ (by norm_num))
  have hwt : (w : ℝ) ≤ t * (epsilon / 2) * Fintype.card I :=
    hw.trans (mul_le_mul_of_nonneg_right hA (Nat.cast_nonneg _))
  have hext : (w : ℝ) * (-Real.log t) ≤ epsilon / 2 * Fintype.card I := by
    calc
      _ ≤ (w : ℝ) * t⁻¹ := mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg _)
      _ ≤ (t * (epsilon / 2) * Fintype.card I) * t⁻¹ := mul_le_mul_of_nonneg_right hwt (inv_nonneg.mpr ht.le)
      _ = _ := by field_simp [ht.ne']
  calc
    _ ≤ Real.exp (t * Fintype.card I) / t ^ w :=
      (le_div_iff₀ (pow_pos ht _)).mpr (card_hammingBall_mul_pow_le_exp w hwn t ht.le ht1)
    _ = Real.exp (t * Fintype.card I - w * Real.log t) := by
      rw [Real.exp_sub, Real.exp_nat_mul, Real.exp_log ht]
    _ ≤ _ := by
      apply Real.exp_le_exp.mpr
      have hn : 0 ≤ (Fintype.card I : ℝ) := by positivity
      have hFirst := mul_le_mul_of_nonneg_right hte hn
      linarith only [hFirst, hext]

end

end QLDPCEncoding
