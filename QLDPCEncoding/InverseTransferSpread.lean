import QLDPCEncoding.NativeInverseRigidity

/-!
# Weight spread in the free transfer and the bare inverse
-/

namespace QLDPCEncoding

open QEC.Coding

noncomputable section

section EntryCounts

variable {I K O : Type} [Fintype I] [Fintype K] [Fintype O]
  [DecidableEq I] [DecidableEq K] [DecidableEq O]

theorem hammingWeight_unit_word (i : I) : HammingWeight (Pi.single i (1 : Bit) : Bits I) = 1 := by
  have h : hammingSupport (Pi.single i (1 : Bit) : Bits I) = {i} := by
    ext j
    by_cases hj : j = i
    · subst j
      simp [hammingSupport]
    · simp [hammingSupport, Pi.single_apply, hj]
  rw [HammingWeight, h, Finset.card_singleton]

omit [Fintype I] in
theorem unit_word_ne_zero (i : I) : (Pi.single i (1 : Bit) : Bits I) ≠ 0 := by
  intro h
  have he := congrFun h i
  simp at he

omit [DecidableEq O] in
theorem card_editedEntries_eq_sum_weights (T : Bits I →ₗ[Bit] Bits O) :
    (editedEntries T).card = ∑ i, HammingWeight (T (Pi.single i 1)) := by
  simp only [editedEntries, Finset.card_filter, Fintype.sum_prod_type, HammingWeight, hammingSupport]
  rw [Finset.sum_comm]

omit [DecidableEq O] in
theorem card_editedEntries_le_card_product (T : Bits I →ₗ[Bit] Bits O) :
    (editedEntries T).card ≤ Fintype.card O * Fintype.card I := by
  simpa only [Fintype.card_prod] using Finset.card_le_univ (editedEntries T)

/-- Each nonzero of the outer map can contribute to at most as many
nonzeros of the composition as there are input entries on that load row. -/
theorem card_editedEntries_comp_le (A : Bits K →ₗ[Bit] Bits O) (W : Bits I →ₗ[Bit] Bits K) (μ : ℕ)
    (hμ : ∀ k, (Finset.univ.filter fun i => W (Pi.single i 1) k ≠ 0).card ≤ μ) :
    (editedEntries (A.comp W)).card ≤ μ * (editedEntries A).card := by
  classical
  let cover (p : O × K) : Finset (O × I) :=
    (Finset.univ.filter fun i => W (Pi.single i 1) p.2 ≠ 0).map
      ⟨fun i => (p.1, i), fun _ _ he => congrArg Prod.snd he⟩
  have he (z : Bits K) (o : O) : A z o = ∑ k, z k * A (Pi.single k 1) o := by
    calc
      _ = A (∑ k, Pi.single k (z k)) o := by rw [word_eq_sum_single]
      _ = _ := by
        rw [map_sum, Finset.sum_apply]
        apply Finset.sum_congr rfl
        intro k _
        have hs : Pi.single k (z k) = z k • (Pi.single k 1 : Bits K) := by
          funext j
          by_cases h : j = k <;> simp [Pi.single_apply, h, Ne.symm]
        rw [hs, map_smul, Pi.smul_apply, smul_eq_mul]
  have hSubset : editedEntries (A.comp W) ⊆ (editedEntries A).biUnion cover := by
    rintro ⟨o, i⟩ hi
    have hn : A (W (Pi.single i 1)) o ≠ 0 := (Finset.mem_filter.mp hi).2
    rw [he] at hn
    have hMiddle : ∃ k, W (Pi.single i 1) k ≠ 0 ∧ A (Pi.single k 1) o ≠ 0 := by
      by_contra h
      apply hn
      apply Finset.sum_eq_zero
      intro k _
      by_contra hTerm
      exact h ⟨k, fun hw => hTerm (by rw [hw, zero_mul]), fun ha => hTerm (by rw [ha, mul_zero])⟩
    obtain ⟨k, hw, ha⟩ := hMiddle
    exact Finset.mem_biUnion.mpr ⟨(o, k), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩,
      Finset.mem_map.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw⟩, rfl⟩⟩
  calc
    _ ≤ ((editedEntries A).biUnion cover).card := Finset.card_le_card hSubset
    _ ≤ ∑ p ∈ editedEntries A, (cover p).card := Finset.card_biUnion_le
    _ ≤ ∑ _p ∈ editedEntries A, μ :=
      Finset.sum_le_sum (fun p _ => by simpa only [cover, Finset.card_map] using hμ p.2)
    _ = _ := by simp [mul_comm]

end EntryCounts

theorem nativeFreeLoadWeight_pos {degree rows : ℕ} (hRows : 0 < rows) (hFree : 2 * rows < degree) :
    0 < nativeFreeLoadWeight degree rows :=
  Nat.mul_pos (Nat.mul_pos hRows (Nat.sub_pos_of_lt hFree)) ((Nat.zero_le _).trans_lt hFree)

namespace SystematicNativePivot

variable {A J G : Type} [Group G] [Fintype A] [Fintype J] [Fintype G]
  [DecidableEq A] [DecidableEq J] [DecidableEq G]
  {L : PairedLabels A G} {H : Matrix J A Bit} (P : SystematicNativePivot L H)

/-- Linear line distance supplies the systematic-distance scale even
when the quantum distance of the block is small. -/
theorem inverseSystematicDistance_of_line_bound (side : PivotSide) {δ : ℝ}
    (hFree : 2 * Fintype.card J < Fintype.card A)
    (hLine : ∀ x : Line A G, (∀ i, side.linear (endpointBlock L H i) x = 0) → x ≠ 0 →
      δ * Fintype.card A * Fintype.card G ≤ (HammingWeight x : ℝ)) :
    δ * Fintype.card G ≤ (P.inverseSystematicDistance side : ℝ) := by
  obtain ⟨z, hz, hStar⟩ := P.exists_inverseSystematicDistance_word side hFree
  have hL := hLine (P.completeFreeLine side z) (P.completeFreeLine_endpoint side z) (P.completeFreeLine_ne_zero side z hz)
  have hC := P.completeFreeLine_weight_le side z (Fintype.card A) (fun _ => Finset.card_le_univ _)
  rw [hStar] at hC
  have hCR : (HammingWeight (P.completeFreeLine side z) : ℝ) ≤
      (P.inverseSystematicDistance side : ℝ) * Fintype.card A := by
    rw [mul_comm]
    exact_mod_cast hC
  have hPos : (0 : ℝ) < Fintype.card A := by exact_mod_cast (Nat.zero_le _).trans_lt hFree
  apply le_of_mul_le_mul_right _ hPos
  calc
    _ = δ * Fintype.card A * Fintype.card G := by ring
    _ ≤ _ := hL.trans hCR

def nativeFreeTransfer (side : PivotSide) : Line P.lineFreeLabels G →ₗ[Bit] Line J G :=
  (P.pivotMap side).symm.toLinearMap.comp (P.freeLoadMap side)

theorem nativeFreeTransfer_column_weight_ge (side : PivotSide) (j : P.lineFreeLabels × G) :
    P.inverseSystematicDistance side - 1 ≤ HammingWeight (P.nativeFreeTransfer side (Pi.single j 1)) := by
  have h := P.inverseSystematicDistance_le_word side (Pi.single j 1) (unit_word_ne_zero j)
  rw [hammingWeight_unit_word] at h
  exact Nat.sub_le_iff_le_add.mpr (h.trans_eq (Nat.add_comm _ _))

/-- Every sufficiently small literal cut through the free transfer
has full column rank. -/
theorem nativeFreeTransfer_cut_full_rank (side : PivotSide) (inputs : Finset (P.lineFreeLabels × G))
    (outputs : Finset (J × G)) (hSmall : inputs.card + outputs.card < P.inverseSystematicDistance side) :
    cutRank (P.nativeFreeTransfer side) inputs outputs = inputs.card := by
  have hLoad : ∀ j ∈ inputs, ∀ i ∉ inputs,
      (LinearMap.id : Line P.lineFreeLabels G →ₗ[Bit] Line P.lineFreeLabels G) (Pi.single j 1) i = 0 := by
    intro j hj i hi
    have he : i ≠ j := fun h => hi (h.symm ▸ hj)
    change (Pi.single j (1 : Bit) : Line P.lineFreeLabels G) i = 0
    simp [Pi.single_apply, he]
  have h := cutRank_lower_bound (P.nativeFreeTransfer side) LinearMap.id inputs outputs inputs _
    hLoad (P.inverseSystematicDistance_le_word side)
  rw [min_eq_left (by omega)] at h
  exact le_antisymm
    (cutRank_le_activeColumns (P.nativeFreeTransfer side) inputs inputs outputs fun _ hi hn => (hn hi).elim) h

/-- Every transfer column has linear weight once the systematic distance
is linear, so the complete transfer has quadratically many nonzeros. -/
theorem nativeFreeTransfer_entries_quadratic (side : PivotSide) {δ : ℝ}
    (S : NativePivotScales P side δ) (hg : 2 ≤ δ * Fintype.card G) :
    ((((Fintype.card A - 2 * Fintype.card J : ℕ) : ℝ) * δ) / 2) * (Fintype.card G : ℝ) ^ 2 ≤
      ((editedEntries (P.nativeFreeTransfer side)).card : ℝ) := by
  let n := Fintype.card G
  let f := Fintype.card A - 2 * Fintype.card J
  let d := P.inverseSystematicDistance side
  have hPos : 1 ≤ d := by
    exact_mod_cast (show (1 : ℝ) ≤ d from (by linarith only [hg, S.distance_lower]))
  have hD : δ * n / 2 ≤ ((d - 1 : ℕ) : ℝ) := by
    rw [Nat.cast_sub hPos]
    dsimp only [d, n]
    linarith only [hg, S.distance_lower]
  have h := Finset.sum_le_sum (s := (Finset.univ : Finset (P.lineFreeLabels × G)))
    (fun j _ => P.nativeFreeTransfer_column_weight_ge side j)
  have hCount : (Fintype.card (P.lineFreeLabels × G) : ℝ) * ((d - 1 : ℕ) : ℝ) ≤
      ((editedEntries (P.nativeFreeTransfer side)).card : ℝ) := by
    rw [card_editedEntries_eq_sum_weights]
    exact_mod_cast (by simpa [d] using h :
      Fintype.card (P.lineFreeLabels × G) * (d - 1) ≤ ∑ j, HammingWeight (P.nativeFreeTransfer side (Pi.single j 1)))
  rw [Fintype.card_prod, P.card_lineFreeLabels, Nat.cast_mul] at hCount
  calc
    _ = ((f : ℝ) * n) * (δ * n / 2) := by dsimp only [f, n]; ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left hD (by positivity)).trans hCount

theorem nativeBareInverse_entries_quadratic (side : PivotSide) {δ : ℝ}
    (S : NativePivotScales P side δ) (hg : 2 ≤ δ * Fintype.card G) :
    let degree := Fintype.card A
    let rows := Fintype.card J
    let v := nativeFreeLoadWeight degree rows
    let coefficient := (((degree - 2 * rows : ℕ) : ℝ) * δ) / (2 * v)
    0 < coefficient ∧ coefficient * (Fintype.card G : ℝ) ^ 2 ≤
      ((editedEntries (P.pivotMap side).symm.toLinearMap).card : ℝ) := by
  let degree := Fintype.card A
  let rows := Fintype.card J
  let f := degree - 2 * rows
  let v := nativeFreeLoadWeight degree rows
  have hδ := S.δ_pos
  have hf : (0 : ℝ) < f := by exact_mod_cast Nat.sub_pos_of_lt S.free_pos
  have hv : (0 : ℝ) < v := by exact_mod_cast nativeFreeLoadWeight_pos S.rows_pos S.free_pos
  have hμ : ∀ k, (Finset.univ.filter fun j => P.freeLoadMap side (Pi.single j 1) k ≠ 0).card ≤ v := by
    simpa only [v, nativeFreeLoadWeight, P.card_lineFreeLabels] using (P.freeLoad_column_row_weights side).2
  have hN := card_editedEntries_comp_le (P.pivotMap side).symm.toLinearMap (P.freeLoadMap side) v hμ
  have hN' : ((editedEntries (P.nativeFreeTransfer side)).card : ℝ) ≤
      ((editedEntries (P.pivotMap side).symm.toLinearMap).card : ℝ) * v := by
    rw [mul_comm]
    exact_mod_cast hN
  have h := (P.nativeFreeTransfer_entries_quadratic side S hg).trans hN'
  change 0 < (f : ℝ) * δ / (2 * v) ∧ (f : ℝ) * δ / (2 * v) * (Fintype.card G : ℝ) ^ 2 ≤ _
  refine ⟨by positivity, ?_⟩
  rw [div_mul_eq_mul_div]
  apply (div_le_iff₀ (by positivity : 0 < 2 * (v : ℝ))).mpr
  linarith only [h]

end SystematicNativePivot

end

end QLDPCEncoding
