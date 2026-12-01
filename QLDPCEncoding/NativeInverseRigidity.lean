import QLDPCEncoding.NativePivotScales
import QLDPCEncoding.XorRigidityWidth

/-!
# Rigidity of the actual inverse maps in the native encoder
-/

namespace QLDPCEncoding

open QEC.Coding

noncomputable section

/-- A uniform row and column bound for the free native load. -/
def nativeFreeLoadWeight (degree rows : ℕ) : ℕ :=
  rows * (degree - 2 * rows) * degree

def nativeInverseRigidityConstant (degree rows bins : ℕ) (δ : ℝ) : ℝ :=
  let v := nativeFreeLoadWeight degree rows
  let c := δ / (4 * ((v : ℝ) + 1))
  let a := ((degree - 2 * rows : ℕ) : ℝ) / (2 : ℝ) ^ bins
  min (a * δ / (8 * ((v : ℝ) + 1))) (min (a / 2) (δ / 4)) / ((rows : ℝ) / c + 1)

namespace NativePivotScales

variable {A J G : Type} [Group G] [Fintype A] [Fintype J] [Fintype G]
  [DecidableEq A] [DecidableEq J] [DecidableEq G]
  {L : PairedLabels A G} {H : Matrix J A Bit} {P : SystematicNativePivot L H} {side : PivotSide} {δ : ℝ}
  (S : NativePivotScales P side δ)

local notation "degree" => Fintype.card A
local notation "rows" => Fintype.card J
local notation "order" => Fintype.card G
local notation "free" => degree - 2 * rows
local notation "weightBound" => nativeFreeLoadWeight degree rows
local notation "pivotWires" => J × G

include S

/-- The number of bins is chosen solely from the fixed local parameters. -/
theorem exists_rigidity_bins :
    ∃ bins : ℕ, 0 < bins ∧ weightBound ≤ bins ∧ (rows : ℝ) * weightBound / bins ≤ δ / 4 :=
  exists_treewidth_bin_size weightBound (by exact_mod_cast S.rows_pos) S.δ_pos

set_option maxHeartbeats 1000000 in
/-- Entry edits and a low-rank term can reduce the width of a circuit
for this bare inverse only within the manuscript's quadratic tradeoff. -/
theorem rigidity_of_inverse_decomposition
    {V T : Type} [Fintype V] [Fintype T] [DecidableEq V] [DecidableEq T]
    (circuit : XorSignalCircuit pivotWires pivotWires V) (D : GraphTreeDecomposition circuit.signalGraph T)
    (J₀ E : Line J G →ₗ[Bit] Line J G) (bins w j : ℕ)
    (hBins : 0 < bins) (hWeight : weightBound ≤ bins) (hBin : (rows : ℝ) * weightBound / bins ≤ δ / 4)
    (hWidth : ∀ t, (D.bag t).card ≤ w + 1) (hRank : Module.finrank Bit J₀.range ≤ j)
    (hInv : (P.pivotMap side).symm.toLinearMap = circuit.outputMap + J₀ + E) :
    0 < nativeInverseRigidityConstant degree rows bins δ ∧
      nativeInverseRigidityConstant degree rows bins δ * (order : ℝ) ^ 2 ≤
        ((w : ℝ) + j + 1) * ((order : ℝ) + (editedEntries E).card) := by
  have hRows : (0 : ℝ) < rows := by exact_mod_cast S.rows_pos
  have hFree : (0 : ℝ) < (free : ℕ) := by exact_mod_cast Nat.sub_pos_of_lt S.free_pos
  have hOrder : 0 < order := Fintype.card_pos
  have hColsRows :
      (∀ i, HammingWeight (P.freeLoadMap side (Pi.single i 1)) ≤ weightBound) ∧
      ∀ j, (Finset.univ.filter fun i => P.freeLoadMap side (Pi.single i 1) j ≠ 0).card ≤ weightBound := by
    simpa only [P.card_lineFreeLabels, nativeFreeLoadWeight] using P.freeLoad_column_row_weights side
  have hSize : ((free : ℕ) : ℝ) * order ≤ Fintype.card (P.lineFreeLabels × G) := by
    simp only [Fintype.card_prod, P.card_lineFreeLabels, Nat.cast_mul, le_refl]
  have hPivotSize : (Fintype.card pivotWires : ℝ) ≤ (rows : ℝ) * order := by
    simp only [Fintype.card_prod, Nat.cast_mul, le_refl]
  have hDistance (z : Line P.lineFreeLabels G) (hz : z ≠ 0) :
      P.inverseSystematicDistance side ≤
        HammingWeight z + HammingWeight ((circuit.outputMap + J₀ + E) (P.freeLoadMap side z)) := by
    rw [← hInv]
    exact P.inverseSystematicDistance_le_word side z hz
  simpa only [nativeInverseRigidityConstant] using
    circuit.rigidity_treewidth_of_linear_scales (P.freeLoadMap side) D J₀ E
      order (P.inverseSystematicDistance side) weightBound weightBound bins w j weightBound rows δ (free : ℕ)
      hOrder hRows S.δ_pos hFree hBins le_rfl hWeight hBin hWidth hRank hColsRows.1 hColsRows.2 hDistance
      hSize S.distance_lower hPivotSize

/-- The same constant bounds treewidth for an exact inverse circuit. -/
theorem treewidth_of_inverse_circuit
    {V T : Type} [Fintype V] [Fintype T] [DecidableEq V] [DecidableEq T]
    (circuit : XorSignalCircuit pivotWires pivotWires V) (D : GraphTreeDecomposition circuit.signalGraph T)
    (bins w : ℕ) (hBins : 0 < bins) (hWeight : weightBound ≤ bins)
    (hBin : (rows : ℝ) * weightBound / bins ≤ δ / 4) (hWidth : ∀ t, (D.bag t).card ≤ w + 1)
    (hInv : circuit.outputMap = (P.pivotMap side).symm.toLinearMap) :
    0 < nativeInverseRigidityConstant degree rows bins δ ∧
      nativeInverseRigidityConstant degree rows bins δ * (order : ℝ) ≤ (w : ℝ) + 1 := by
  have hZero : Module.finrank Bit (LinearMap.range (0 : Line J G →ₗ[Bit] Line J G)) ≤ 0 := by simp
  have hExact : (P.pivotMap side).symm.toLinearMap = circuit.outputMap + 0 + 0 := by simpa using hInv.symm
  obtain ⟨hPos, h⟩ := S.rigidity_of_inverse_decomposition circuit D 0 0 bins w 0 hBins hWeight hBin hWidth hZero hExact
  simp only [Nat.cast_zero, add_zero, editedEntries, LinearMap.zero_apply, Pi.zero_apply, ne_eq, not_true_eq_false,
    Finset.filter_false, Finset.card_empty] at h
  have hG : (0 : ℝ) < order := by exact_mod_cast (Fintype.card_pos : 0 < order)
  exact ⟨hPos, le_of_mul_le_mul_right (by simpa only [pow_two, ← mul_assoc] using h) hG⟩

end NativePivotScales

/-- Linear entry edits and a rank budget smaller than a fixed fraction
of the group order still leave a linear width bound. -/
theorem inverseWidth_of_linear_edits_and_small_rank {κ editRatio g width rank edits : ℝ}
    (hκ : 0 < κ) (hE : 0 ≤ editRatio) (hg : 0 < g) (hw : 0 ≤ width) (hr : 0 ≤ rank)
    (htrade : κ * g ^ 2 ≤ (width + rank + 1) * (g + edits))
    (he : edits ≤ editRatio * g) (hj : rank + 1 ≤ κ / (2 * (1 + editRatio)) * g) :
    κ / (2 * (1 + editRatio)) * g ≤ width := by
  have hPos : 0 < 1 + editRatio := by positivity
  have hscale : κ * g ^ 2 ≤ ((width + rank + 1) * (1 + editRatio)) * g := calc
    _ ≤ (width + rank + 1) * (g + edits) := htrade
    _ ≤ (width + rank + 1) * (g + editRatio * g) :=
      mul_le_mul_of_nonneg_left (add_le_add le_rfl he) (by positivity)
    _ = _ := by ring
  have hsum : κ / (1 + editRatio) * g ≤ width + rank + 1 := by
    rw [div_mul_eq_mul_div]
    apply (div_le_iff₀ hPos).mpr
    exact le_of_mul_le_mul_right (by simpa only [pow_two, ← mul_assoc] using hscale) hg
  have heq : κ / (1 + editRatio) * g = 2 * (κ / (2 * (1 + editRatio)) * g) := by
    field_simp [hPos.ne']
  linarith only [hsum, heq, hj]

end

end QLDPCEncoding
