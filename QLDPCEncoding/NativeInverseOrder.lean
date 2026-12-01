import QLDPCEncoding.InverseTransferSpread
import QLDPCEncoding.LogarithmicPeriod
import Mathlib.GroupTheory.OrderOfElement

/-!
# The order of the actual normalized native inverse round
-/

namespace QLDPCEncoding

open QEC.Coding
open scoped Matrix

noncomputable section

private theorem hammingWeight_power_le {I : Type} [Fintype I] [DecidableEq I] (T : Module.End Bit (Bits I))
    (b : ℕ) (hw : ∀ i, HammingWeight (T (Pi.single i 1)) ≤ b) (k : ℕ) (x : Bits I) :
    HammingWeight ((T ^ k) x) ≤ b ^ k * HammingWeight x := by
  induction k generalizing x with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, Module.End.mul_apply]
    calc
      _ ≤ b ^ k * HammingWeight (T x) := ih (T x)
      _ ≤ _ := by
        rw [pow_succ b, Nat.mul_assoc]
        exact Nat.mul_le_mul_left _ (weight_apply_le_column_bound T b hw x)

namespace PivotSide

variable {J G : Type} [Group G] [Fintype G] [Fintype J] [DecidableEq J]

theorem linear_pow (side : PivotSide) (M : Matrix J J (MonoidAlgebra Bit G)) (k : ℕ) :
    side.linear (M ^ k) = (side.linear M) ^ k := by
  cases side
  · exact map_pow regularLineHom M k
  · exact map_pow rightRegularLineHom M k

end PivotSide

namespace SystematicNativePivot

variable {A J G : Type} [Group G] [Fintype A] [Fintype J] [Fintype G]
  [DecidableEq A] [DecidableEq J] [DecidableEq G]
  {L : PairedLabels A G} {H : Matrix J A Bit} (P : SystematicNativePivot L H)

/-- The actual round uses the pivot divided by its augmentation. -/
def nativeInverseRound : (Matrix J J (MonoidAlgebra Bit G))ˣ :=
  inverseAugmentationUnit P.pivot * P.pivot

def nativeInverseOrder : ℕ := orderOf P.nativeInverseRound

omit [DecidableEq G] in
/-- An elementary kernel supplies a logarithmic upper bound on the
actual order, since that order divides the verified dyadic period. -/
theorem nativeInverseOrder_pos_and_le (hG : IsPGroup 2 G) (E : Subgroup G) (hE : ∀ e : E, e ^ 2 = 1)
    (hIndex : Nat.card (G ⧸ E) ≤ Nat.log 2 (Nat.card G)) :
    0 < P.nativeInverseOrder ∧ P.nativeInverseOrder ≤ 2 + 4 * Fintype.card J * Nat.log 2 (Fintype.card G) := by
  obtain ⟨j, hj, hu⟩ := exists_logarithmic_inversePeriod E hE hIndex (Fintype.card J)
  have hPow : P.nativeInverseRound ^ (2 ^ j : ℕ) = 1 := by
    apply Units.ext
    change ((inverseAugmentationUnit P.pivot).val * P.pivot.val) ^ (2 ^ j : ℕ) = 1
    exact inverseAugmentation_period P.pivot hG j hj
  have hDvd : P.nativeInverseOrder ∣ 2 ^ j := orderOf_dvd_of_pow_eq_one hPow
  have hPos : 0 < (2 ^ j : ℕ) := by positivity
  refine ⟨Nat.pos_of_ne_zero ?_, (Nat.le_of_dvd hPos hDvd).trans ?_⟩
  · intro h
    rw [h, zero_dvd_iff] at hDvd
    exact hPos.ne' hDvd
  · simpa only [Nat.card_eq_fintype_card] using hu

omit [DecidableEq G] in
private theorem nativeRoundPower_solves_transfer (side : PivotSide) (hOrder : 0 < P.nativeInverseOrder)
    (z : Line P.lineFreeLabels G) :
    P.nativeFreeTransfer side z = (side.linear P.nativeInverseRound.val ^ (P.nativeInverseOrder - 1))
      (side.linear ((inverseAugmentationUnit P.pivot).val * P.freeLoadBlock) z) := by
  let N := inverseAugmentationUnit P.pivot
  let U := P.nativeInverseRound.val
  have h : U ^ P.nativeInverseOrder = 1 := by
    change (P.nativeInverseRound ^ orderOf P.nativeInverseRound).val = _
    rw [pow_orderOf_eq_one]
    rfl
  have hPred := predecessor_pow_mul U hOrder h
  have hM : (P.pivot⁻¹).val = U ^ (P.nativeInverseOrder - 1) * N.val := calc
    _ = 1 * (P.pivot⁻¹).val := (one_mul _).symm
    _ = (U ^ (P.nativeInverseOrder - 1) * U) * (P.pivot⁻¹).val := by rw [hPred]
    _ = U ^ (P.nativeInverseOrder - 1) * N.val * (P.pivot.val * (P.pivot⁻¹).val) := by
      simp only [U, N, nativeInverseRound, Units.val_mul, Matrix.mul_assoc]
    _ = _ := by rw [Units.mul_inv, Matrix.mul_one]
  change (side.invertible P.pivot).symm (side.linear P.freeLoadBlock z) = _
  rw [side.invertible_symm_apply, hM, side.linear_mul, LinearMap.comp_apply, side.linear_pow,
    side.linear_mul, LinearMap.comp_apply]

def nativeRoundWeight (degree rows : ℕ) : ℕ := max 2 (rows * rows * degree)

/-- A fixed number of normalized rounds has bounded spread. It is
enough here that the power agrees with the inverse on free loads. -/
theorem inverseSystematicDistance_le_round_spread (side : PivotSide)
    (hFree : 2 * Fintype.card J < Fintype.card A) (rounds : ℕ)
    (hRun : ∀ z, P.nativeFreeTransfer side z = (side.linear P.nativeInverseRound.val ^ rounds)
      (side.linear ((inverseAugmentationUnit P.pivot).val * P.freeLoadBlock) z)) :
    P.inverseSystematicDistance side ≤ 1 + nativeFreeLoadWeight (Fintype.card A) (Fintype.card J) *
      nativeRoundWeight (Fintype.card A) (Fintype.card J) ^ rounds := by
  let N := inverseAugmentationUnit P.pivot
  let C : Matrix J J Bit := ((Units.map (augmentation (E := G)).toRingHom.mapMatrix.toMonoidHom P.pivot)⁻¹).val
  have hN : N.val = C.map (algebraMap Bit (MonoidAlgebra Bit G)) := rfl
  let Cp := P.localChange.val.submatrix id P.second
  let Cf : Matrix A P.lineFreeLabels Bit := P.localChange.val.submatrix id Subtype.val
  have hM : P.pivot.val = normalizedShiftedBlock L H Cp := P.pivot_eq
  have hW : P.freeLoadBlock = normalizedShiftedBlock L H Cf := rfl
  have hRound := normalizedShiftedBlock_terms_le L H Cp C
  have hLoad := normalizedShiftedBlock_terms_le L H Cf C
  rw [← hN, ← hM] at hRound
  rw [← hN, ← hW, P.card_lineFreeLabels] at hLoad
  let b := nativeRoundWeight (Fintype.card A) (Fintype.card J)
  let v := nativeFreeLoadWeight (Fintype.card A) (Fintype.card J)
  have hB (i : J × G) : HammingWeight (side.linear P.nativeInverseRound.val (Pi.single i 1)) ≤ b := by
    refine ((side.column_row_weights P.nativeInverseRound.val).1 i).trans ?_
    exact hRound.trans (le_max_right _ _)
  have hV (i : P.lineFreeLabels × G) :
      HammingWeight (side.linear (N.val * P.freeLoadBlock) (Pi.single i 1)) ≤ v :=
    ((side.column_row_weights (N.val * P.freeLoadBlock)).1 i).trans hLoad
  have hNonempty : Nonempty P.lineFreeLabels := Fintype.card_pos_iff.mp
    (P.card_lineFreeLabels.symm ▸ Nat.sub_pos_of_lt hFree)
  obtain ⟨a⟩ := hNonempty
  let w : P.lineFreeLabels × G := (a, 1)
  have hDist := P.inverseSystematicDistance_le_word side (Pi.single w 1) (unit_word_ne_zero w)
  change P.inverseSystematicDistance side ≤ HammingWeight (Pi.single w (1 : Bit) : Line P.lineFreeLabels G) +
    HammingWeight (P.nativeFreeTransfer side (Pi.single w 1)) at hDist
  rw [hammingWeight_unit_word, hRun] at hDist
  refine hDist.trans (Nat.add_le_add le_rfl ?_)
  exact (hammingWeight_power_le _ b hB rounds _).trans
    ((Nat.mul_le_mul_left _ (hV w)).trans_eq (Nat.mul_comm _ _))

/-- At linear systematic distance, the true order has a logarithmic
lower bound with local constants. -/
theorem nativeInverseOrder_log_lower (side : PivotSide) {δ : ℝ}
    (S : NativePivotScales P side δ) (hOrder : 0 < P.nativeInverseOrder) (hLarge : 2 ≤ δ * Fintype.card G) :
    let v := nativeFreeLoadWeight (Fintype.card A) (Fintype.card J)
    let b := nativeRoundWeight (Fintype.card A) (Fintype.card J)
    Real.log (δ * Fintype.card G / (2 * v)) ≤ ((P.nativeInverseOrder - 1 : ℕ) : ℝ) * Real.log b := by
  let v := nativeFreeLoadWeight (Fintype.card A) (Fintype.card J)
  let b := nativeRoundWeight (Fintype.card A) (Fintype.card J)
  have hv : (0 : ℝ) < v := by exact_mod_cast nativeFreeLoadWeight_pos S.rows_pos S.free_pos
  have hSpread := P.inverseSystematicDistance_le_round_spread side S.free_pos _ (P.nativeRoundPower_solves_transfer side hOrder)
  have hCast : (P.inverseSystematicDistance side : ℝ) ≤ 1 + (v : ℝ) * (b : ℝ) ^ (P.nativeInverseOrder - 1) := by
    exact_mod_cast hSpread
  have hPow : δ * Fintype.card G / (2 * (v : ℝ)) ≤ (b : ℝ) ^ (P.nativeInverseOrder - 1) := by
    apply (div_le_iff₀ (by positivity)).mpr
    linarith only [hCast, S.distance_lower, hLarge]
  have hPos : 0 < δ * (Fintype.card G : ℝ) / (2 * (v : ℝ)) :=
    div_pos (lt_of_lt_of_le (by norm_num) hLarge) (by positivity)
  have hLog := Real.log_le_log hPos hPow
  simpa only [Real.log_pow] using hLog

/-- Beyond a fixed size, the lower bound is a positive multiple of the
logarithm of the group order. -/
theorem nativeInverseOrder_logarithmic (side : PivotSide) {δ : ℝ}
    (S : NativePivotScales P side δ) (hOrder : 0 < P.nativeInverseOrder)
    (hLarge : 2 ≤ δ * Fintype.card G)
    (hSize : (2 * (nativeFreeLoadWeight (Fintype.card A) (Fintype.card J) : ℝ) / δ) ^ 2 ≤ Fintype.card G) :
    let b := nativeRoundWeight (Fintype.card A) (Fintype.card J)
    0 < (2 * Real.log b)⁻¹ ∧ Real.log (Fintype.card G) / (2 * Real.log b) ≤ (P.nativeInverseOrder : ℝ) := by
  let v := nativeFreeLoadWeight (Fintype.card A) (Fintype.card J)
  let b := nativeRoundWeight (Fintype.card A) (Fintype.card J)
  let g := Fintype.card G
  have hv : (0 : ℝ) < v := by exact_mod_cast nativeFreeLoadWeight_pos S.rows_pos S.free_pos
  have hg : (0 : ℝ) < g := by exact_mod_cast (Fintype.card_pos : 0 < Fintype.card G)
  have hδ := S.δ_pos
  have hsq : (g : ℝ) ≤ (δ * (g : ℝ) / (2 * v)) ^ 2 := calc
    _ = (δ / (2 * (v : ℝ))) ^ 2 * (((2 * (v : ℝ)) / δ) ^ 2 * (g : ℝ)) := by field_simp [hv.ne', hδ.ne']
    _ ≤ (δ / (2 * (v : ℝ))) ^ 2 * ((g : ℝ) * g) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hSize hg.le) (sq_nonneg _)
    _ = _ := by ring
  have hLog := Real.log_le_log hg hsq
  rw [Real.log_pow] at hLog
  have hPos : 0 < Real.log b := Real.log_pos (by
    exact_mod_cast ((by decide : 1 < 2).trans_le (le_max_left 2 (Fintype.card J * Fintype.card J * Fintype.card A))))
  have h := P.nativeInverseOrder_log_lower side S hOrder hLarge
  have hSub : ((P.nativeInverseOrder - 1 : ℕ) : ℝ) ≤ (P.nativeInverseOrder : ℝ) := by exact_mod_cast Nat.sub_le _ _
  have hTerm := mul_le_mul_of_nonneg_right hSub hPos.le
  change 0 < (2 * Real.log b)⁻¹ ∧ Real.log (g : ℝ) / (2 * Real.log b) ≤ (P.nativeInverseOrder : ℝ)
  refine ⟨by positivity, (div_le_iff₀ (by positivity)).mpr ?_⟩
  dsimp only at h
  linarith only [hLog, h, hTerm]

end SystematicNativePivot

end

end QLDPCEncoding
