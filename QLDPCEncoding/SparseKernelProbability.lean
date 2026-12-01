import QLDPCEncoding.PairedLocalChoice
import QLDPCEncoding.SparseIntersectionCounting

/-!
# Failure probability of the sparse intersection bound

Group witnesses by dimension, count the spaces by low-weight bases,
and use the exact restriction event for each fixed space.
-/

namespace QLDPCEncoding

open QEC.Coding

noncomputable section

variable {A C : Type*} [Fintype A] [Fintype C]

private abbrev SparseSpace (A : Type*) [Fintype A] (weight v : ℕ) :=
  {U : Submodule Bit (Bits A) // IsSpannedByLowWeight U weight ∧ Module.finrank Bit U = v}

/-- The failure mass of the sparse intersection gap is bounded by a
sum of the dimension-wise rank penalties times the number of possible
low-weight bases. -/
theorem finiteUniformMass_not_sparseIntersectionGap_le (weight k : ℕ) (hk : k ≤ Fintype.card C) :
    finiteUniformMass (Matrix C A Bit) (fun H => ¬ HasSparseIntersectionGap H.mulVecLin.ker weight k) ≤
      ∑ i : Fin k, (Nat.card {x : Bits A // HammingWeight x ≤ weight} : ℝ) ^ (i.val + 1) *
        ((((i.val + 1) / 2 + 1 : ℕ) : ℝ) * 2 ^ (i.val + 1) /
          2 ^ ((Fintype.card C - (i.val + 1) / 2) * ((i.val + 1) - (i.val + 1) / 2))) := by
  classical
  let M := Matrix C A Bit
  let bad (v : ℕ) (U : SparseSpace A weight v) (H : M) : Prop :=
    v ≤ 2 * Module.finrank Bit (U.1 ⊓ H.mulVecLin.ker : Submodule Bit (Bits A))
  let event (i : Fin k) (H : M) : Prop := ∃ U : SparseSpace A weight (i.val + 1), bad (i.val + 1) U H
  have hCover : ∀ H : M, ¬ HasSparseIntersectionGap H.mulVecLin.ker weight k → ∃ i, event i H := by
    intro H hH
    by_contra hn
    apply hH
    intro U hSparse hPos hRank
    let v := Module.finrank Bit U
    let i : Fin k := ⟨v - 1, by
      change 0 < v at hPos
      change v ≤ k at hRank
      omega⟩
    have hi : i.val + 1 = v := Nat.sub_add_cancel hPos
    by_contra hbad
    let W : SparseSpace A weight (i.val + 1) := ⟨U, hSparse, hi.symm⟩
    have hW : bad (i.val + 1) W H := by
      change i.val + 1 ≤ 2 * Module.finrank Bit (U ⊓ H.mulVecLin.ker : Submodule Bit (Bits A))
      rw [hi]
      exact Nat.le_of_not_gt hbad
    exact hn ⟨i, W, hW⟩
  refine (finiteUniformMass_mono hCover).trans ((finiteUniformMass_exists_le_sum event).trans ?_)
  apply Finset.sum_le_sum
  intro i _
  let v := i.val + 1
  let S := SparseSpace A weight v
  let : Fintype S := Fintype.ofFinite S
  let bound : ℝ := (((v / 2 + 1 : ℕ) : ℝ) * 2 ^ v) / 2 ^ ((Fintype.card C - v / 2) * (v - v / 2))
  have hv : v ≤ Fintype.card C := (Nat.succ_le_of_lt i.isLt).trans hk
  have hFixed (U : S) : finiteUniformMass M (bad v U) ≤ bound := by
    have hC : Module.finrank Bit U.1 / 2 ≤ Fintype.card C := by
      rw [U.2.2]
      exact (Nat.div_le_self _ _).trans hv
    have hc := card_large_kernel_intersection_mul_codimension (C := C) U.1 hC
    dsimp only at hc
    rw [U.2.2] at hc
    have hMass := finiteUniformMass_le_div_of_card_mul_le (p := bad v U) (by positivity) hc
    simpa only [bound, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using hMass
  change finiteUniformMass M (fun H => ∃ U : S, bad v U H) ≤ _
  calc
    _ ≤ ∑ U : S, finiteUniformMass M (bad v U) := finiteUniformMass_exists_le_sum _
    _ ≤ ∑ _U : S, bound := Finset.sum_le_sum (fun U _ => hFixed U)
    _ = (Nat.card S : ℝ) * bound := by simp [Nat.card_eq_fintype_card, nsmul_eq_mul]
    _ ≤ _ := by
      have hc := card_sparse_subspaces_le (A := A) weight v
      have hc' : (Nat.card S : ℝ) ≤ (Nat.card {x : Bits A // HammingWeight x ≤ weight} : ℝ) ^ v := by
        exact_mod_cast hc
      exact mul_le_mul_of_nonneg_right hc' (by positivity)

private theorem sum_positive_powers_le (q : ℝ) (hq : 0 ≤ q) (h1 : q < 1) (k : ℕ) :
    (∑ i : Fin k, q ^ (i.val + 1)) ≤ q / (1 - q) := by
  induction k with
  | zero => simpa using div_nonneg hq (sub_nonneg.mpr h1.le)
  | succ k ih =>
    rw [Fin.sum_univ_succ]
    have htail : (∑ i : Fin k, q ^ (i.succ.val + 1)) = (∑ i : Fin k, q ^ (i.val + 1)) * q := by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl (fun _ _ => pow_succ _ _)
    rw [htail]
    change q ^ 1 + _ ≤ _
    rw [pow_one]
    calc
      _ ≤ q + (q / (1 - q)) * q := add_le_add le_rfl (mul_le_mul_of_nonneg_right ih hq)
      _ = _ := by field_simp [ne_of_gt (sub_pos.mpr h1)] <;> ring

private theorem sparse_codimension_ge {r v : ℕ} (hv : v ≤ r) :
    (r / 4) * v ≤ (r - v / 2) * (v - v / 2) := by
  have hr' : 2 * (r / 4) ≤ r - v / 2 := by omega
  have hv' : v ≤ 2 * (v - v / 2) := by omega
  calc
    _ ≤ (r / 4) * (2 * (v - v / 2)) := Nat.mul_le_mul_left _ hv'
    _ = (2 * (r / 4)) * (v - v / 2) := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ hr'

/-- A Hamming-ball bound at exponent one sixteenth of the row count
makes the total sparse intersection failure exponentially small. -/
theorem finiteUniformMass_not_sparseIntersectionGap_le_geometric (weight k : ℕ)
    (hk : k ≤ Fintype.card C) (hrows : 64 ≤ Fintype.card C)
    (hball : (Nat.card {x : Bits A // HammingWeight x ≤ weight} : ℝ) ≤ 2 ^ (Fintype.card C / 16)) :
    finiteUniformMass (Matrix C A Bit) (fun H => ¬ HasSparseIntersectionGap H.mulVecLin.ker weight k) ≤
      2 / 2 ^ (Fintype.card C / 16) := by
  let r := Fintype.card C
  let b := r / 16
  let q : ℝ := 1 / 2 ^ b
  let ball : ℝ := Nat.card {x : Bits A // HammingWeight x ≤ weight}
  have hq : 0 ≤ q := by positivity
  have hb : 1 ≤ b := by change 1 ≤ r / 16; change 64 ≤ r at hrows; omega
  have hqHalf : q ≤ 1 / 2 := by
    change 1 / (2 : ℝ) ^ b ≤ 1 / 2
    apply one_div_le_one_div_of_le (by norm_num)
    simpa only [pow_one] using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hb
  have hqOne : q < 1 := hqHalf.trans_lt (by norm_num)
  have hMargin : 2 * b + 2 ≤ r / 4 := by
    change 2 * (r / 16) + 2 ≤ r / 4
    change 64 ≤ r at hrows
    omega
  calc
    _ ≤ _ := finiteUniformMass_not_sparseIntersectionGap_le weight k hk
    _ ≤ ∑ i : Fin k, q ^ (i.val + 1) := by
      apply Finset.sum_le_sum
      intro i _
      let v := i.val + 1
      let d := (r - v / 2) * (v - v / 2)
      have hv : v ≤ r := (Nat.succ_le_of_lt i.isLt).trans hk
      have hExp : b * v + (v + v) + b * v ≤ d := by
        calc
          _ = (2 * b + 2) * v := by ring
          _ ≤ (r / 4) * v := Nat.mul_le_mul_right _ hMargin
          _ ≤ _ := sparse_codimension_ge hv
      have hvPow : (((v / 2 + 1 : ℕ) : ℝ)) ≤ 2 ^ v := by
        have hvv : v + 1 ≤ 2 ^ v := Nat.lt_two_pow_self
        exact_mod_cast (Nat.succ_le_succ (Nat.div_le_self v 2)).trans hvv
      change ball ^ v * ((((v / 2 + 1 : ℕ) : ℝ) * 2 ^ v) / 2 ^ d) ≤ q ^ v
      rw [show q ^ v = 1 / (2 : ℝ) ^ (b * v) by simp only [q, div_pow, one_pow, pow_mul]]
      simp only [← mul_div_assoc]
      apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
      calc
        _ ≤ (((2 : ℝ) ^ b) ^ v * (2 ^ v * 2 ^ v)) * 2 ^ (b * v) := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          exact mul_le_mul (pow_le_pow_left₀ (by positivity) hball v)
            (mul_le_mul_of_nonneg_right hvPow (by positivity)) (by positivity) (by positivity)
        _ = (2 : ℝ) ^ (b * v + (v + v) + b * v) := by simp only [pow_add, pow_mul]
        _ ≤ _ := by rw [one_mul]; exact pow_le_pow_right₀ (by norm_num) hExp
    _ ≤ q / (1 - q) := sum_positive_powers_le q hq hqOne k
    _ ≤ 2 * q := by
      apply (div_le_iff₀ (sub_pos.mpr hqOne)).mpr
      have h := mul_nonneg hq (sub_nonneg.mpr hqHalf)
      nlinarith only [h]
    _ = _ := by simp only [q, mul_one_div, b, r]

end

end QLDPCEncoding
