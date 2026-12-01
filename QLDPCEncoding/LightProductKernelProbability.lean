import QLDPCEncoding.PairedLocalChoice
import QLDPCEncoding.ProductKernelProbability
import QLDPCEncoding.SmallProductExpansion

/-!
# The small-weight rank bound for two random checks

For high-rank words the two random checks have a quadratic exponent
penalty. Only words in the prescribed Hamming ball need to be counted.
-/

namespace QLDPCEncoding

open QEC.Coding

noncomputable section

variable {A B C D : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D]

/-- The rank test on all product-kernel words within a weight budget. -/
def HasLightProductKernelRankBound (P : Matrix C A Bit) (Q : Matrix D B Bit) (weight rankBound : ℕ) : Prop :=
  ∀ X : Matrix A B Bit, P * X * Q.transpose = 0 → HammingWeight (Tanner.matrixWord X) ≤ weight → X.rank ≤ rankBound

/-- The probability that any word within the weight budget violates
the rank bound, counted by a Hamming ball and a fixed-word penalty. -/
theorem finiteUniformMass_not_lightProductKernelRankBound_le (weight k : ℕ)
    (hC : 2 * k ≤ Fintype.card C) (hD : 2 * k ≤ Fintype.card D) :
    finiteUniformMass (Matrix C A Bit × Matrix D B Bit) (fun p => ¬ HasLightProductKernelRankBound p.1 p.2 weight (2 * k)) ≤
      (Nat.card {x : Bits (A × B) // HammingWeight x ≤ weight} : ℝ) *
        (((k + 1 : ℕ) : ℝ) * 2 ^ Fintype.card B + 1) / 2 ^ (k * k) := by
  classical
  let Ω := Matrix C A Bit × Matrix D B Bit
  let HeavyRank := {X : Matrix A B Bit // HammingWeight (Tanner.matrixWord X) ≤ weight ∧ 2 * k < X.rank}
  let event (X : HeavyRank) (p : Ω) := p.1 * X.1 * p.2.transpose = 0
  let bound : ℝ := (((k + 1 : ℕ) : ℝ) * 2 ^ Fintype.card B + 1) / 2 ^ (k * k)
  have hcover : ∀ p : Ω, ¬ HasLightProductKernelRankBound p.1 p.2 weight (2 * k) → ∃ X, event X p := by
    intro p hp
    by_contra hn
    apply hp
    intro X hP hw
    by_contra hr
    exact hn ⟨⟨X, hw, Nat.lt_of_not_ge hr⟩, hP⟩
  have hFixed (X : HeavyRank) : finiteUniformMass Ω (event X) ≤ bound := by
    have hc := card_fixed_productKernel_mul_rank_square X.1 k hC hD X.2.2.le
    have hm := finiteUniformMass_le_div_of_card_mul_le (p := event X) (by positivity) hc
    simpa only [bound, Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one] using hm
  let f (X : HeavyRank) : {x : Bits (A × B) // HammingWeight x ≤ weight} := ⟨Tanner.matrixWord X.1, X.2.1⟩
  have hinj : Function.Injective f := by
    intro X Y h
    apply Subtype.ext
    apply Matrix.ext
    intro i j
    exact congrFun (congrArg Subtype.val h) (i, j)
  have hCard : (Nat.card HeavyRank : ℝ) ≤ (Nat.card {x : Bits (A × B) // HammingWeight x ≤ weight} : ℝ) := by
    exact_mod_cast Nat.card_le_card_of_injective f hinj
  refine (finiteUniformMass_mono hcover).trans ((finiteUniformMass_exists_le_sum event).trans ?_)
  calc
    ∑ X : HeavyRank, finiteUniformMass Ω (event X) ≤ ∑ _X : HeavyRank, bound :=
      Finset.sum_le_sum (fun X _ => hFixed X)
    _ = (Nat.card HeavyRank : ℝ) * bound := by simp [Nat.card_eq_fintype_card, nsmul_eq_mul]
    _ ≤ (Nat.card {x : Bits (A × B) // HammingWeight x ≤ weight} : ℝ) * bound :=
      mul_le_mul_of_nonneg_right hCard (by positivity)
    _ = _ := by simp only [bound, mul_div_assoc]

end

end QLDPCEncoding
