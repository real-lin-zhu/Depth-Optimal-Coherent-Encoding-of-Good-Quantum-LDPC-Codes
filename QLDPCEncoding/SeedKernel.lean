import QLDPCEncoding.Algebra
import QEC.Coding.ExpanderCodes.ProductExpansionProbability

/-!
# A fixed local kernel for the seed edge code

For lengths divisible by 192, a finite binomial estimate and Lean-QECert's
distance union bound give a binary kernel of relative distance at least
1/64 with one check per three symbols.
-/

namespace QLDPCEncoding

open QEC.Coding QEC.Coding.ProductExpansion

universe u

private theorem seedKernel_weight_count_lt (m : ℕ) (hm : 0 < m) :
    ∑ t : Fin (3 * m), (192 * m).choose t.val * 2 ^ t.val < 2 ^ (64 * m) := by
  have hcount : (∑ t ∈ Finset.range (3 * m), ((192 * m).choose t : ℝ) * (2 : ℝ) ^ t) ≤
      (16 : ℝ) ^ (3 * m) * ((9 : ℝ) / 8) ^ (192 * m) := by
    calc
      _ ≤ ∑ t ∈ Finset.range (3 * m), (16 : ℝ) ^ (3 * m) *
          (((192 * m).choose t : ℝ) * ((1 : ℝ) / 8) ^ t) := by
        apply Finset.sum_le_sum
        intro t ht
        have h16 : (16 : ℝ) ^ t ≤ (16 : ℝ) ^ (3 * m) := pow_le_pow_right₀ (by norm_num) (Finset.mem_range.mp ht).le
        have h2 : (2 : ℝ) ^ t = (16 : ℝ) ^ t * ((1 : ℝ) / 8) ^ t := by rw [← mul_pow]; norm_num
        rw [h2, mul_left_comm]
        exact mul_le_mul_of_nonneg_right h16 (by positivity)
      _ ≤ ∑ t ∈ Finset.range (192 * m + 1), (16 : ℝ) ^ (3 * m) *
          (((192 * m).choose t : ℝ) * ((1 : ℝ) / 8) ^ t) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega)) (fun _ _ _ => by positivity)
      _ = _ := by
        rw [← Finset.mul_sum]
        congr 1
        have h := add_pow ((1 : ℝ) / 8) 1 (192 * m)
        norm_num only [one_pow, mul_one, nsmul_eq_mul] at h
        simpa only [show ((1 : ℝ) / 8) + 1 = 9 / 8 by norm_num, mul_comm] using h.symm
  have hbase : ((9 : ℝ) / 8) ^ (192 * m) ≤ (2 : ℝ) ^ (48 * m) := by
    have hb : ((9 : ℝ) / 8) ^ 8 ≤ (2 : ℝ) ^ 2 := by norm_num
    have h := pow_le_pow_left₀ (show 0 ≤ ((9 : ℝ) / 8) ^ 8 by positivity) hb (24 * m)
    simpa only [← pow_mul, show 8 * (24 * m) = 192 * m by omega, show 2 * (24 * m) = 48 * m by omega] using h
  have h16 : (16 : ℝ) ^ (3 * m) = (2 : ℝ) ^ (12 * m) := by
    rw [show (16 : ℝ) = 2 ^ (4 : ℕ) by norm_num, ← pow_mul]
    congr 1
    omega
  have hR : (∑ t ∈ Finset.range (3 * m), ((192 * m).choose t : ℝ) * (2 : ℝ) ^ t) < (2 : ℝ) ^ (64 * m) := by
    calc
      _ ≤ (16 : ℝ) ^ (3 * m) * ((9 : ℝ) / 8) ^ (192 * m) := hcount
      _ ≤ (16 : ℝ) ^ (3 * m) * (2 : ℝ) ^ (48 * m) := mul_le_mul_of_nonneg_left hbase (by positivity)
      _ < _ := by
        rw [h16, ← pow_add]
        exact pow_lt_pow_right₀ (by norm_num) (by omega)
  rw [Fin.sum_univ_eq_sum_range (fun t : ℕ => (192 * m).choose t * 2 ^ t)]
  exact_mod_cast hR

/-- A fixed local parity check with the rate and distance required by
the edge-code construction. -/
theorem exists_seedKernel (I : Type u) [Fintype I] (m : ℕ) (hm : 0 < m) (hI : Fintype.card I = 192 * m) :
    ∃ P : Bits I →ₗ[Bit] Bits (Fin (64 * m)),
      ∀ x : Bits I, P x = 0 → x ≠ 0 → (1 / 64 : ℝ) * Fintype.card I ≤ (HammingWeight x : ℝ) := by
  classical
  let R := ULift.{u} (Fin (64 * m))
  let bad := badChecksForDistance (F := Bit) (W := I) (R := R) (3 * m)
  let total := Nat.card (Matrix R I Bit)
  have hbad : Nat.card bad * 2 ^ (64 * m) ≤
      (∑ t : Fin (3 * m), (192 * m).choose t.val * 2 ^ t.val) * total := by
    simpa only [bad, total, R, hI, Fintype.card_ulift, Fintype.card_fin, Nat.card_eq_fintype_card (α := Bit), ZMod.card] using
      card_badChecksForDistance_mul_field_pow_rows_le_choose_sum (F := Bit) (W := I) (R := R) (3 * m)
  have hlt : Nat.card bad < total := by
    have ht : 0 < total := Nat.card_pos
    have h := hbad.trans_lt (Nat.mul_lt_mul_of_pos_right (seedKernel_weight_count_lt m hm) ht)
    rw [Nat.mul_comm (2 ^ (64 * m)) total] at h
    exact Nat.lt_of_mul_lt_mul_right h
  have hex : ∃ M : Matrix R I Bit, ¬ ∃ x : Bits I, x ≠ 0 ∧ HammingWeight x < 3 * m ∧ M.mulVec x = 0 := by
    by_contra! h
    have hs : Function.Surjective (Subtype.val : bad → Matrix R I Bit) := fun M => ⟨⟨M, h M⟩, rfl⟩
    exact (not_le_of_gt hlt) (Nat.card_le_card_of_surjective _ hs)
  obtain ⟨M, hM⟩ := hex
  let lower := LinearEquiv.funCongrLeft Bit Bit (Equiv.ulift.symm : Fin (64 * m) ≃ R)
  refine ⟨lower.toLinearMap.comp M.mulVecLin, fun x hzero hne => ?_⟩
  have hzero' : M.mulVec x = 0 := lower.injective (hzero.trans (map_zero lower).symm)
  have hd : 3 * m ≤ HammingWeight x := Nat.le_of_not_gt (fun hw => hM ⟨x, hne, hw, hzero'⟩)
  have hscale : (1 / 64 : ℝ) * Fintype.card I = ((3 * m : ℕ) : ℝ) := by
    rw [hI]
    push_cast
    ring
  rw [hscale]
  exact_mod_cast hd

end QLDPCEncoding
