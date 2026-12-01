import QLDPCEncoding.NativePivotLoads
import QLDPCEncoding.CSSReducedWeight
import QLDPCEncoding.CutRank
import QLDPCEncoding.QuotientDistance
import QEC.Coding.QuantumTanner.RobustnessTransport

/-!
# Weight of systematic completions of native lines
-/

namespace QLDPCEncoding

open QEC.Coding QEC.Coding.QuantumTanner
open scoped Matrix

noncomputable section

variable {A B G : Type} [Fintype A] [Fintype B] [Fintype G]
  [DecidableEq A] [DecidableEq B] [DecidableEq G]

/-- A local change applied at every address has the same column weight
bound as the change on one address. -/
theorem hammingWeight_atAddresses_le (T : Bits A →ₗ[Bit] Bits B) (c : ℕ)
    (hT : ∀ a, HammingWeight (T (Pi.single a 1)) ≤ c) (x : Line A G) :
    HammingWeight (atAddresses T x) ≤ c * HammingWeight x := by
  apply weight_apply_le_column_bound
  rintro ⟨a, g⟩
  let e : B ↪ B × G := ⟨fun b => (b, g), fun _ _ h => congrArg Prod.fst h⟩
  have hEntry (b : B) (h : G) :
      atAddresses T (Pi.single (a, g) 1) (b, h) =
        if h = g then T (Pi.single a 1) b else 0 := by
    rw [atAddresses_apply]
    by_cases he : h = g
    · subst h
      rw [if_pos rfl]
      have hx : (fun a' : A => (Pi.single (a, g) (1 : Bit) : Line A G) (a', g)) = Pi.single a 1 := by
        funext a'
        simp [Pi.single_apply]
      rw [hx]
    · rw [if_neg he]
      have hz : (fun a' : A => (Pi.single (a, g) (1 : Bit) : Line A G) (a', h)) = 0 := by
        funext a'
        simp [he]
      rw [hz, map_zero]
      rfl
  have hs : hammingSupport (atAddresses T (Pi.single (a, g) 1)) =
      (hammingSupport (T (Pi.single a 1))).map e := by
    ext ⟨b, h⟩
    simp only [hammingSupport, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, hEntry]
    by_cases he : h = g
    · subst h
      simp only [if_true]
      refine ⟨fun hb => ⟨b, hb, rfl⟩, ?_⟩
      rintro ⟨b', hb', hEq⟩
      have hbb : b' = b := congrArg Prod.fst hEq
      rwa [← hbb]
    · rw [if_neg he]
      exact ⟨fun h0 => (h0 rfl).elim, fun ⟨_, _, hEq⟩ => (he (congrArg Prod.snd hEq).symm).elim⟩
  change (hammingSupport _).card ≤ c
  rw [hs, Finset.card_map]
  exact hT a

namespace SystematicNativePivot

variable {J : Type} [Group G] [Fintype J] [DecidableEq J]
variable {L : PairedLabels A G} {H : Matrix J A Bit} (P : SystematicNativePivot L H)

/-- Place a free word on its own labels and apply the actual systematic
line change. This uses the same local matrix and parity solve as the encoder. -/
def completeFreeLine (side : PivotSide) (z : Line P.lineFreeLabels G) : Line A G :=
  side.invertible P.lineChangeUnit (padLine P.lineFreeLabels z)

theorem completeFreeLine_ne_zero (side : PivotSide) (z : Line P.lineFreeLabels G) (hz : z ≠ 0) :
    P.completeFreeLine side z ≠ 0 := by
  intro h
  unfold completeFreeLine at h
  have hp := (side.invertible P.lineChangeUnit).injective (h.trans (map_zero _).symm)
  apply hz
  simpa only [selectLine_padLine, map_zero] using congrArg (selectLine P.lineFreeLabels) hp

theorem completeFreeLine_endpoint (side : PivotSide) (z : Line P.lineFreeLabels G) (i : Bool) :
    side.linear (endpointBlock L H i) (P.completeFreeLine side z) = 0 := by
  have hz : selectLine (P.pivotLabels i) (padLine P.lineFreeLabels z) = 0 := by
    funext ⟨a, g⟩
    exact dif_neg (P.pivot_not_mem_lineFreeLabels i a)
  cases side
  · change regularLine (endpointBlock L H i) (P.leftChange (padLine P.lineFreeLabels z)) = 0
    have he : regularLine (endpointBlock L H i) = L.leftEndpoint H i := by
      apply LinearMap.ext
      intro x
      funext ⟨j, g⟩
      exact regularLine_endpointBlock_apply L H i x j g
    have hx := DFunLike.congr_fun (P.leftEndpoint_after_change i) (padLine P.lineFreeLabels z)
    change L.leftEndpoint H i (P.leftChange (padLine P.lineFreeLabels z)) = P.leftPivotChange i
      (selectLine (P.pivotLabels i) (padLine P.lineFreeLabels z)) at hx
    rw [he, hx, hz, map_zero]
  · change rightRegularLine (endpointBlock L H i) (P.rightChange (padLine P.lineFreeLabels z)) = 0
    have hx := DFunLike.congr_fun (P.rightRegularEndpoint_after_change i) (padLine P.lineFreeLabels z)
    change rightRegularLine (endpointBlock L H i) (P.rightChange (padLine P.lineFreeLabels z)) = P.rightPivotChange i
      (selectLine (P.pivotLabels i) (padLine P.lineFreeLabels z)) at hx
    rw [hx, hz, map_zero]

/-- The weight before the local change is exactly the sum of the
message weight and the solved parity weight. -/
theorem completeFreeLine_weight_le (side : PivotSide) (z : Line P.lineFreeLabels G) (c : ℕ)
    (hC : ∀ a, HammingWeight (P.localChange.val.mulVecLin (Pi.single a 1)) ≤ c) :
    HammingWeight (P.completeFreeLine side z) ≤
      c * (HammingWeight z + HammingWeight ((P.pivotMap side).symm (P.freeLoadMap side z))) := by
  let x := padLine P.lineFreeLabels z
  let y := side.linear P.shearUnit.val x
  have hi : (x ∘ P.splitWires) ∘ Sum.inl = P.padFreeInput z := rfl
  have hp : (x ∘ P.splitWires) ∘ Sum.inr = 0 := by
    funext ⟨j, g⟩
    exact dif_neg (P.pivot_not_mem_lineFreeLabels true (P.pivotLabelEquiv true j))
  have hShear : y ∘ P.splitWires = updatedLine (side.linear P.loadBlock) (P.pivotMap side) (x ∘ P.splitWires) := by
    cases side
    · exact P.leftShear_split x
    · exact P.rightShear_split x
  have hWeight : HammingWeight y =
      HammingWeight z + HammingWeight ((P.pivotMap side).symm (P.freeLoadMap side z)) := calc
    _ = HammingWeight (y ∘ P.splitWires) := (hammingWeight_comp_equiv P.splitWires y).symm
    _ = _ := by
      rw [hShear, updatedLine, hi, hp, zero_add, P.loadBlock_padFreeInput, hammingWeight_sum_elim, P.hammingWeight_padFreeInput]
  have hLocal : P.completeFreeLine side z = atAddresses P.localChange.val.mulVecLin y := by
    cases side
    · change regularLine (P.localUnit * P.shearUnit).val x = _
      rw [Units.val_mul, regularLine_mul, LinearMap.comp_apply]
      exact DFunLike.congr_fun (regularLine_local P.localChange.val) _
    · change P.rightChange x = _
      exact DFunLike.congr_fun P.rightChange_factors x
  rw [hLocal, ← hWeight]
  exact hammingWeight_atAddresses_le _ _ hC _

/-- Minimum nonzero message-plus-parity weight for this physical inverse. -/
def inverseSystematicDistance (side : PivotSide) : ℕ :=
  sInf {d | ∃ z : Line P.lineFreeLabels G, z ≠ 0 ∧
    HammingWeight z + HammingWeight ((P.pivotMap side).symm (P.freeLoadMap side z)) = d}

theorem inverseSystematicDistance_left_eq_regular :
    P.inverseSystematicDistance .left = regularSystematicDistance (P.pivot⁻¹).val P.freeLoadBlock := rfl

theorem inverseSystematicDistance_le_word (side : PivotSide) (z : Line P.lineFreeLabels G) (hz : z ≠ 0) :
    P.inverseSystematicDistance side ≤ HammingWeight z + HammingWeight ((P.pivotMap side).symm (P.freeLoadMap side z)) :=
  Nat.sInf_le ⟨z, hz, rfl⟩

theorem exists_inverseSystematicDistance_word (side : PivotSide)
    (hFree : 2 * Fintype.card J < Fintype.card A) :
    ∃ z : Line P.lineFreeLabels G, z ≠ 0 ∧ HammingWeight z +
      HammingWeight ((P.pivotMap side).symm (P.freeLoadMap side z)) = P.inverseSystematicDistance side := by
  let : Nonempty P.lineFreeLabels := Fintype.card_pos_iff.mp
    (P.card_lineFreeLabels.symm ▸ Nat.sub_pos_of_lt hFree)
  let weights : Set ℕ := {d | ∃ z : Line P.lineFreeLabels G, z ≠ 0 ∧
    HammingWeight z + HammingWeight ((P.pivotMap side).symm (P.freeLoadMap side z)) = d}
  have hWeights : weights.Nonempty := ⟨_, 1, one_ne_zero, rfl⟩
  exact Nat.sInf_mem hWeights

theorem inverseSystematicDistance_le_card (side : PivotSide)
    (hFree : 2 * Fintype.card J < Fintype.card A) :
    P.inverseSystematicDistance side ≤ (Fintype.card A - Fintype.card J) * Fintype.card G := by
  obtain ⟨z, _, h⟩ := P.exists_inverseSystematicDistance_word side hFree
  rw [← h]
  have hw {I : Type} [Fintype I] (u : Bits I) : HammingWeight u ≤ Fintype.card I := Finset.card_le_univ _
  refine (Nat.add_le_add (hw z) (hw _)).trans ?_
  simp only [Fintype.card_prod, P.card_lineFreeLabels, ← Nat.add_mul]
  exact Nat.mul_le_mul_right _ (by omega)

end SystematicNativePivot

end

end QLDPCEncoding
