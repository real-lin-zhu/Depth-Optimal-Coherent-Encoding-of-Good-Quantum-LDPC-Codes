import QLDPCEncoding.NativeInverseRigidity
import QLDPCEncoding.BandedFeedback

/-!
# Feedback rank for both native pivots after sparse coordinate changes
-/

namespace QLDPCEncoding

open QEC.Coding

noncomputable section

def nativeFeedbackRankConstant (free bins : ℕ) (δ : ℝ) : ℝ :=
  min ((free : ℝ) / (2 : ℝ) ^ bins) (δ / 4) / 2

def nativeFeedbackBlockFraction (free c v ell bins : ℕ) (δ : ℝ) : ℝ :=
  min ((δ / 4) / (((c * v : ℕ) : ℝ) + 1))
    (nativeFeedbackRankConstant free bins δ / (((2 * ell * v : ℕ) : ℝ) + 1))

theorem nativeFeedbackBlockFraction_pos {free c v ell bins : ℕ} {δ : ℝ} (hf : 0 < free) (hδ : 0 < δ) :
    0 < nativeFeedbackBlockFraction free c v ell bins δ := by
  have hf' : (0 : ℝ) < free := by exact_mod_cast hf
  unfold nativeFeedbackBlockFraction nativeFeedbackRankConstant
  positivity

/-- Fixed coordinate weights give one bin count for every group size. -/
theorem exists_nativeFeedbackBins (rows c v : ℕ) {δ : ℝ} (hRows : 0 < rows) (hc : 1 ≤ c) (hδ : 0 < δ) :
    ∃ bins : ℕ, 0 < bins ∧ v ≤ bins ∧ (rows : ℝ) * ((c * v : ℕ) : ℝ) / bins ≤ δ / 4 := by
  obtain ⟨bins, hBins, hw, h⟩ := exists_treewidth_bin_size (c * v) (by exact_mod_cast hRows : (0 : ℝ) < rows) hδ
  exact ⟨bins, hBins, (Nat.le_mul_of_pos_left _ (by omega : 0 < c)).trans hw, h⟩

private theorem block_cost_of_fraction (count a g : ℕ) (cap : ℝ)
    (h : (a : ℝ) ≤ cap / ((count : ℝ) + 1) * g) : ((count * a : ℕ) : ℝ) ≤ cap * g := by
  have hc : 0 < (count : ℝ) + 1 := by positivity
  calc
    _ ≤ ((count : ℝ) + 1) * (a : ℝ) := by
      rw [Nat.cast_mul]
      exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by norm_num)) (by positivity)
    _ ≤ ((count : ℝ) + 1) * (cap / ((count : ℝ) + 1) * (g : ℝ)) :=
      mul_le_mul_of_nonneg_left h hc.le
    _ = _ := by field_simp [hc.ne']

namespace SystematicNativePivot

variable {A J G : Type} [Group G] [Fintype A] [Fintype J] [Fintype G]
  [DecidableEq A] [DecidableEq J] [DecidableEq G]
  {L : PairedLabels A G} {H : Matrix J A Bit} (P : SystematicNativePivot L H)

/-- Sparse changes of the equations preserve bounded column weights
of the free load, with the product of the two column bounds. -/
theorem changedFreeLoad_column_weight (side : PivotSide) (equations : Line J G →ₗ[Bit] Line J G)
    (c : ℕ) (hc : ∀ i, HammingWeight (equations (Pi.single i 1)) ≤ c) (j : P.lineFreeLabels × G) :
    HammingWeight (equations (P.freeLoadMap side (Pi.single j 1))) ≤
      c * nativeFreeLoadWeight (Fintype.card A) (Fintype.card J) := by
  refine (weight_apply_le_column_bound equations c hc _).trans (Nat.mul_le_mul_left c ?_)
  simpa only [nativeFreeLoadWeight, P.card_lineFreeLabels] using (P.freeLoad_column_row_weights side).1 j

end SystematicNativePivot

namespace NativePivotScales

variable {A J G : Type} [Group G] [Fintype A] [Fintype J] [Fintype G]
  [DecidableEq A] [DecidableEq J] [DecidableEq G]
  {L : PairedLabels A G} {H : Matrix J A Bit} {P : SystematicNativePivot L H} {side : PivotSide} {δ : ℝ}
  (S : NativePivotScales P side δ)

local notation "rows" => Fintype.card J
local notation "order" => Fintype.card G
local notation "free" => Fintype.card A - 2 * rows
local notation "pivotWires" => J × G

include S

set_option maxHeartbeats 1000000 in
/-- A narrow banded sweep requires linear-rank feedback once its block
size is below a fixed fraction of the group order. The fraction and
rank coefficient are independent of the group. -/
theorem feedback_rank_of_small_blocks
    (equations parity : Line J G ≃ₗ[Bit] Line J G) (sweep feedback : Line J G →ₗ[Bit] Line J G)
    (hPivot : (parity.trans ((P.pivotMap side).trans equations)).toLinearMap = sweep + feedback)
    {blocks : ℕ} (block : pivotWires → Fin blocks) (bins c v ell a b : ℕ)
    (hBins : 0 < bins) (hv : v ≤ bins) (hOrder : bins ≤ order) (hScale : 4 ≤ δ * order)
    (hBin : (rows : ℝ) * ((c * v : ℕ) : ℝ) / bins ≤ δ / 4)
    (hRank : Module.finrank Bit feedback.range ≤ b)
    (hParity : ∀ i, HammingWeight (parity (Pi.single i 1)) ≤ c)
    (hLoad : ∀ j, HammingWeight (equations (P.freeLoadMap side (Pi.single j 1))) ≤ v)
    (hSize : ∀ k, (Finset.univ.filter fun i => block i = k).card ≤ a)
    (hBand : ∀ o i, (block o).val + ell < (block i).val ∨ (block i).val + ell < (block o).val →
      sweep (Pi.single i 1) o = 0)
    (hSmall : (a : ℝ) ≤ nativeFeedbackBlockFraction free c v ell bins δ * order) :
    0 < nativeFeedbackRankConstant free bins δ ∧
      nativeFeedbackRankConstant free bins δ * order ≤ (b : ℝ) := by
  have hFree : (0 : ℝ) < (free : ℕ) := by exact_mod_cast Nat.sub_pos_of_lt S.free_pos
  have hQ : bins ≤ Fintype.card pivotWires := by
    rw [Fintype.card_prod]
    exact hOrder.trans (Nat.le_mul_of_pos_left _ S.rows_pos)
  have hSmall₁ : (a : ℝ) ≤ (δ / 4) / (((c * v : ℕ) : ℝ) + 1) * order :=
    hSmall.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity))
  have hSmall₂ : (a : ℝ) ≤ nativeFeedbackRankConstant free bins δ / (((2 * ell * v : ℕ) : ℝ) + 1) * order :=
    hSmall.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity))
  have hBlock := (block_cost_of_fraction (c * v) a order (δ / 4) hSmall₁).trans_eq
    (show δ / 4 * (order : ℝ) = δ * (order : ℝ) / 4 by ring)
  have hBoundary := block_cost_of_fraction (2 * ell * v) a order (nativeFeedbackRankConstant free bins δ) hSmall₂
  have hFinite := feedback_rank_after_sparse_changes (L := bins) (P.pivotMap side) equations parity sweep feedback
    (P.freeLoadMap side) hPivot block ell a b c v (P.inverseSystematicDistance side) hBins hv hQ hRank hParity hLoad
    hSize hBand (P.inverseSystematicDistance_le_word side)
  have hQReal : (Fintype.card pivotWires : ℝ) ≤ (rows : ℝ) * order := by
    simp only [Fintype.card_prod, Nat.cast_mul, le_refl]
  have hMReal : ((free : ℕ) : ℝ) * order ≤ Fintype.card (P.lineFreeLabels × G) := by
    simp only [Fintype.card_prod, P.card_lineFreeLabels, Nat.cast_mul, le_refl]
  simpa only [nativeFeedbackRankConstant] using
    feedback_rank_of_linear_scales order (Fintype.card pivotWires) (Fintype.card (P.lineFreeLabels × G))
      c v ell a b (P.inverseSystematicDistance side) bins rows δ (free : ℕ)
      S.δ_pos hFree hBins hv hQReal hMReal S.distance_lower hScale hBin hBlock hBoundary hFinite

end NativePivotScales

end

end QLDPCEncoding
