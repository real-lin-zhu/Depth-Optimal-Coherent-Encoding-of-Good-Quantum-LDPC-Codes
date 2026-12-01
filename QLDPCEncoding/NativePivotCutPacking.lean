import QLDPCEncoding.CayleyTranslatePartition
import QLDPCEncoding.NativeSelectedCayley
import QLDPCEncoding.NativePivotIndex
import QLDPCEncoding.SparseLoadPacking

/-!
# A native matched cut from a partition of the addresses
-/

namespace QLDPCEncoding

open QEC.Coding

noncomputable section

private theorem card_color_filter {U V : Type*} [Fintype V] [DecidableEq V]
    (coords : Finset U) (color : U → V) (keep : V → Prop) [DecidablePred keep] :
    (coords.filter (fun x => keep (color x))).card =
      ∑ c : V, if keep c then (coords.filter (fun x => color x = c)).card else 0 := by
  classical
  rw [← Finset.sum_filter, sum_card_filter_swap (Finset.univ.filter keep) coords (fun c x => color x = c)]
  have he (x : U) : ((Finset.univ.filter keep).filter (fun c => color x = c)).card =
      if keep (color x) then 1 else 0 := by
    by_cases h : keep (color x)
    · have hh : (Finset.univ.filter keep).filter (fun c => color x = c) = {color x} := by
        ext c
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        constructor
        · exact fun hu => hu.2.symm
        · rintro rfl
          exact ⟨h, rfl⟩
      rw [hh, Finset.card_singleton, if_pos h]
    · have hh : (Finset.univ.filter keep).filter (fun c => color x = c) = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro c hc
        obtain ⟨hc', rfl⟩ := Finset.mem_filter.mp hc
        exact h (Finset.mem_filter.mp hc').2
      rw [hh, Finset.card_empty, if_neg h]
  simp only [he, Finset.card_filter]

private theorem card_packed_color_bins {U V : Type*} [Fintype V] [DecidableEq V]
    (coords : Finset U) (color : U → V) {ell : ℕ} (assign : V → Fin ell) (chosen : Finset (Fin ell)) :
    (coords.filter (fun x => assign (color x) ∈ chosen)).card =
      ∑ b ∈ chosen, binWeight Finset.univ (fun c => (coords.filter (fun x => color x = c)).card) assign b := by
  rw [card_color_filter coords color (fun c => assign c ∈ chosen)]
  unfold binWeight
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro c _
  by_cases hc : assign c ∈ chosen
  · rw [Finset.sum_eq_single (assign c)]
    · simp only [hc, if_true]
    · intro b _ h
      exact if_neg (Ne.symm h)
    · exact fun h => (h hc).elim
  · rw [if_neg hc]
    symm
    apply Finset.sum_eq_zero
    intro b hb
    exact if_neg (fun (h : assign c = b) => hc (h.symm ▸ hb))

namespace SystematicNativePivot

variable {A J G : Type} [Group G] [Fintype A] [Fintype J] [Fintype G]
  [DecidableEq A] [DecidableEq J] [DecidableEq G]
  {L : PairedLabels A G} {H : Matrix J A Bit} (P : SystematicNativePivot L H) (base : P.selectedPivotLabels)

local notation "K" => P.selectedPivotSubgroup base
local notation "ambientGenerators" =>
  Finset.map (Function.Embedding.subtype fun x : G => x ∈ K) (P.selectedPivotGenerators base)
local notation "MoveCut" => cayleyColorCrossings ambientGenerators Finset.univ

private theorem relativePivot_rank_le_color_crossings (color : G → G) (keep : G → Prop) [DecidablePred keep] :
    let V := (Finset.univ : Finset (J × G)).filter (fun p => keep (color p.2))
    cutRank (P.relativePivotMap base).toLinearMap V V ≤ Fintype.card J * (MoveCut color).card := by
  let V := (Finset.univ : Finset (J × G)).filter (fun p => keep (color p.2))
  let active := (Finset.univ : Finset J).product ((MoveCut color).image Prod.snd)
  have hActive : active.card ≤ Fintype.card J * (MoveCut color).card := by
    have he := Finset.card_product (Finset.univ : Finset J) ((MoveCut color).image Prod.snd)
    rw [Finset.card_univ] at he
    exact he.le.trans (Nat.mul_le_mul_left _ Finset.card_image_le)
  refine (cutRank_le_activeColumns _ V active V ?_).trans hActive
  intro i hi hn o ho
  by_contra hEntry
  have hi' : keep (color i.2) := (Finset.mem_filter.mp hi).2
  have ho' : ¬ keep (color o.2) := fun h => ho (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
  have hSeparate : color i.2 ≠ color o.2 := fun h => ho' (h ▸ hi')
  obtain ⟨a, ha⟩ := P.relativePivot_entry_has_shift base i.1 o.1 i.2 o.2 hEntry
  let s := P.selectedRelativeShift base a
  have hAddr : o.2 = s.val * i.2 := ha
  have hne : s ≠ 1 := by
    intro h
    have he : o.2 = i.2 := by simpa only [h, Subgroup.coe_one, one_mul] using hAddr
    exact hSeparate (congrArg color he.symm)
  have hs : s.val ∈ ambientGenerators := Finset.mem_map.mpr
    ⟨s, P.selectedRelativeShift_mem_generators base a hne, rfl⟩
  have hCut : (s.val, i.2) ∈ MoveCut color := Finset.mem_filter.mpr
    ⟨mem_insideCayleyMoves.mpr ⟨hs, Finset.mem_univ _, Finset.mem_univ _⟩, hAddr ▸ hSeparate⟩
  exact hn (Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_image.mpr ⟨(s.val, i.2), hCut, rfl⟩⟩)

set_option maxHeartbeats 1000000 in
/-- Pack literal free loads into a union of address cells. Its forward
cut rank is bounded by the number of sources of crossing moves. -/
theorem exists_nativePivot_matched_cut (B : Finset G) (color : G → G)
    (hCover : ∀ x, x ∈ rightTranslate B (color x)) {ell : ℕ} (hEll : 0 < ell)
    (hv : nativeFreeLoadWeight (Fintype.card A) (Fintype.card J) ≤ ell) :
    let v := nativeFreeLoadWeight (Fintype.card A) (Fintype.card J)
    ∃ (V : Finset (J × G)) (loads : Finset (P.lineFreeLabels × G)),
      V.card ≤ v * (Fintype.card (J × G) / ell + Fintype.card J * B.card) ∧
      Fintype.card (P.lineFreeLabels × G) ⌈/⌉ (ell.choose v) ≤ loads.card ∧
      (∀ j ∈ loads, ∀ i ∉ V, P.relativeFreeLoad base (Pi.single j 1) i = 0) ∧
      cutRank (P.relativePivotMap base).toLinearMap V V ≤ Fintype.card J * (MoveCut color).card := by
  classical
  let v := nativeFreeLoadWeight (Fintype.card A) (Fintype.card J)
  let coordColor (p : J × G) := color p.2
  let coords : Finset (J × G) := Finset.univ
  let weight (c : G) := (coords.filter (fun p => coordColor p = c)).card
  let support (j : P.lineFreeLabels × G) := (hammingSupport (P.relativeFreeLoad base (Pi.single j 1))).image coordColor
  have hWeight (c : G) : weight c ≤ Fintype.card J * B.card := by
    let allowed := (Finset.univ : Finset J).product (rightTranslate B c)
    have hs : coords.filter (fun p => coordColor p = c) ⊆ allowed := by
      intro p hp
      have h : color p.2 = c := (Finset.mem_filter.mp hp).2
      exact Finset.mem_product.mpr ⟨Finset.mem_univ _, h ▸ hCover p.2⟩
    calc
      _ ≤ allowed.card := Finset.card_le_card hs
      _ = _ := by
        have he : allowed.card = (Finset.univ : Finset J).card * (rightTranslate B c).card :=
          Finset.card_product (Finset.univ : Finset J) (rightTranslate B c)
        rw [he, Finset.card_univ, card_rightTranslate]
  have hTotal : (∑ c : G, weight c) ≤ Fintype.card (J × G) := by
    simpa [weight, coords] using
      (card_color_filter coords coordColor (fun _ => True)).symm.le
  have hSupport (j : P.lineFreeLabels × G) : (support j).card ≤ v := by
    refine Finset.card_image_le.trans ?_
    change HammingWeight (leftAddressTranslation (L.generator base.val)⁻¹ (P.freeLoadMap .left (Pi.single j 1))) ≤ v
    rw [hammingWeight_leftAddressTranslation]
    simpa only [v, nativeFreeLoadWeight, P.card_lineFreeLabels] using (P.freeLoad_column_row_weights .left).1 j
  obtain ⟨assign, chosen, _, hSize, hLoads⟩ := pack_sparse_loads (Finset.univ : Finset G) weight support
    hEll hv (fun c _ => hWeight c) hTotal hSupport
  let V := coords.filter (fun p => assign (coordColor p) ∈ chosen)
  let loads := Finset.univ.filter (fun j => (support j).image assign ⊆ chosen)
  have hV := card_packed_color_bins coords coordColor assign chosen
  refine ⟨V, loads, hV.le.trans hSize, hLoads, ?_, P.relativePivot_rank_le_color_crossings base color
    (fun c => assign c ∈ chosen)⟩
  intro j hj i hi
  by_contra hEntry
  have hs : coordColor i ∈ support j := Finset.mem_image.mpr
    ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hEntry⟩, rfl⟩
  exact hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2 (Finset.mem_image_of_mem _ hs)⟩)

end SystematicNativePivot

end

end QLDPCEncoding
