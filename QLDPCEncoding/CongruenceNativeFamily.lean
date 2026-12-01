import QLDPCEncoding.CongruenceSLThreeGap
import QLDPCEncoding.GoodNativeLogarithmicCode

/-!
# Native logarithmic encoders from the three-dimensional congruence seed

The finite matrix kernels have unbounded orders and one absolute walk
norm bound. They supply the seed family for the elementary extension
and native encoder at any target rate strictly between zero and one.
-/

namespace QLDPCEncoding.CongruenceSeed

theorem slThreeSeed_card (t : ℕ) : Fintype.card (Group (Fin 3) t) = 2 ^ (8 * t) := by
  rw [← Nat.card_eq_fintype_card]
  exact card_group_fin_succ 2 t

/-- The seed orders eventually exceed each prescribed block size. -/
theorem slThreeSeed_card_ge (n : ℕ) : ∀ t ≥ n, n ≤ Fintype.card (Group (Fin 3) t) := by
  have hTwo (k : ℕ) : k + 1 ≤ 2 ^ k := by
    induction k with
    | zero => decide
    | succ k ih => rw [pow_succ]; omega
  intro t ht
  rw [slThreeSeed_card]
  exact ht.trans ((Nat.le_succ t).trans ((hTwo t).trans (Nat.pow_le_pow_right (by decide) (by omega))))

/-- At every prescribed rate below one, the checked congruence seeds
give unbounded native blocks with linear distance, bounded check weight
and degree, and exact logarithmic-depth on-block encoders. -/
theorem slThree_exists_good_logarithmic_nativeFamily (rate : ℝ) (hRate0 : 0 < rate) (hRate1 : rate < 1) :
    HasGoodLogarithmicNativeFamily (Group (Fin 3)) slThreeLazyGenerator rate := by
  obtain ⟨lam, h0, h1, hgap⟩ := slThree_uniform_walkNorm
  exact exists_good_logarithmic_nativeFamily_of_seeds (Group (Fin 3)) slThreeLazyGenerator
    slThreeLazyInverseLabel slThreeLazyGenerator_inverse (isPGroup_fin_succ 2) h0 h1 hgap rate hRate0 hRate1

end QLDPCEncoding.CongruenceSeed
