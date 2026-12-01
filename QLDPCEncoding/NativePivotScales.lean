import QLDPCEncoding.NativePivotDistance
import QLDPCEncoding.SliceDistance
import QLDPCEncoding.SystematicEncoder

/-!
# Quantum distance bounds both native systematic inverse distances
-/

namespace QLDPCEncoding

open QEC.Coding QEC.Coding.PauliSymplectic QEC.Coding.StabilizerCode

noncomputable section

section Lines

variable {A B C D E F G : Type} [Group G]
  [Fintype A] [Fintype B] [Fintype C] [Fintype D] [Fintype E] [Fintype F] [Fintype G]
  [DecidableEq A] [DecidableEq B] [DecidableEq C] [DecidableEq D] [DecidableEq G]
  {L : PairedLabels A G} {R : PairedLabels B G} {H : Matrix C A Bit} {J : Matrix D B Bit}
  (N : NativeNormalization L R H J)
  (KA : Module.Basis E Bit (LinearMap.ker H.mulVecLin)) (KB : Module.Basis F Bit (LinearMap.ker J.mulVecLin))

local notation "ZChecks" => nativeZChecks L R H J KA
local notation "XChecks" => nativeXChecks L R H J KB
local notation "horth" => nativeChecks_orthogonal L R H J KA KB

private theorem freeLabels_nonempty {T : Bool → Line A G →ₗ[Bit] Line C G} (S : IdentifiedEndpoints T)
    (h : 2 * Fintype.card C < Fintype.card A) : Nonempty S.separated.freeLabels := by
  rw [← Fintype.card_pos_iff, Fintype.card_coe, SeparatedEndpoints.freeLabels,
    Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
    Finset.card_union_of_disjoint S.separated.disjoint, S.card_pivot, S.card_pivot, ← two_mul]
  exact Nat.sub_pos_of_lt h

include N

/-- Every nonzero word on either line gives a logical on a free slice
of the other direction, at the same physical Hamming weight. -/
theorem NativeNormalization.semanticDistance_le_lineWeights
    (hA : 2 * Fintype.card C < Fintype.card A) (hB : 2 * Fintype.card D < Fintype.card B) {d : ℕ}
    (hd : SemanticStabilizerDistance (binaryCSSSourceValidStabilizerOfParityChecks ZChecks XChecks horth) d) :
    (∀ w : (endpointLineCode (L.leftEndpoint H)).carrier, w.val ≠ 0 → d ≤ HammingWeight w.val) ∧
      ∀ w : (endpointLineCode (R.rightEndpoint J)).carrier, w.val ≠ 0 → d ≤ HammingWeight w.val := by
  obtain ⟨a⟩ := freeLabels_nonempty N.left hA
  obtain ⟨b⟩ := freeLabels_nonempty N.right hB
  obtain ⟨_, _, _, _, hMin⟩ := (semanticStabilizerDistance_iff_minWeight_inBinaryNormalizer_diff _ d).mp hd
  constructor
  · intro w hw
    let z := placeColumn b.val w.val
    obtain ⟨hk, hs⟩ := N.placeColumn_nativeLogical KA KB b w hw
    have hn := (inBinaryNormalizer_binaryCSSStabilizerCodeOfParityChecks_iff ZChecks XChecks horth (cssZCheck z)).mpr
      ⟨(parityCheckKernelCode ZChecks).carrier.zero_mem, hk⟩
    have hs' : ¬ (binaryCSSStabilizerCodeOfParityChecks ZChecks XChecks horth).InGeneratedGroupUpToSign (cssZCheck z) :=
      fun he => hs ((inGeneratedGroupUpToSign_binaryCSSStabilizerCodeOfParityChecks_iff ZChecks XChecks horth _).mp he).2
    exact (hMin _ hn hs').trans_eq ((weight_cssZCheck_eq_hammingWeight z).trans (hammingWeight_placeColumn b.val w.val))
  · intro w hw
    let x := placeRow a.val w.val
    obtain ⟨hk, hs⟩ := N.placeRow_nativeLogical KA KB a w hw
    have hn := (inBinaryNormalizer_binaryCSSStabilizerCodeOfParityChecks_iff ZChecks XChecks horth (cssXCheck x)).mpr
      ⟨hk, (parityCheckKernelCode XChecks).carrier.zero_mem⟩
    have hs' : ¬ (binaryCSSStabilizerCodeOfParityChecks ZChecks XChecks horth).InGeneratedGroupUpToSign (cssXCheck x) :=
      fun he => hs ((inGeneratedGroupUpToSign_binaryCSSStabilizerCodeOfParityChecks_iff ZChecks XChecks horth _).mp he).1
    exact (hMin _ hn hs').trans_eq ((weight_cssXCheck_eq_hammingWeight x).trans (hammingWeight_placeRow a.val w.val))

set_option maxHeartbeats 1000000 in
/-- Relative quantum distance gives a linear systematic distance on both
actual bare pivots, including every admissible choice of their minors. -/
theorem NativeNormalization.nativePivot_distance_scales
    (P : SystematicNativePivot L H) (Q : SystematicNativePivot R.reverseTranslations J)
    (hA : 2 * Fintype.card C < Fintype.card A) (hB : 2 * Fintype.card D < Fintype.card B) {d : ℕ} {distance : ℝ}
    (hd : SemanticStabilizerDistance (binaryCSSSourceValidStabilizerOfParityChecks ZChecks XChecks horth) d)
    (hdist : distance * Fintype.card (Face A B G) ≤ (d : ℝ)) :
    distance * Fintype.card B * Fintype.card G ≤ (P.inverseSystematicDistance .left : ℝ) ∧
      distance * Fintype.card A * Fintype.card G ≤ (Q.inverseSystematicDistance .right : ℝ) := by
  obtain ⟨hLeft, hRight⟩ := N.semanticDistance_le_lineWeights KA KB hA hB hd
  obtain ⟨z, hz, hP⟩ := P.exists_inverseSystematicDistance_word .left hA
  obtain ⟨x, hx, hQ⟩ := Q.exists_inverseSystematicDistance_word .right hB
  have hwP (i : Bool) : L.leftEndpoint H i (P.completeFreeLine .left z) = 0 := by
    funext ⟨j, g⟩
    exact (regularLine_endpointBlock_apply L H i _ j g).symm.trans (congrFun (P.completeFreeLine_endpoint .left z i) (j, g))
  have hwQ (i : Bool) : R.rightEndpoint J i (Q.completeFreeLine .right x) = 0 := by
    rw [rightEndpoint_eq_regularBlock]
    exact Q.completeFreeLine_endpoint .right x i
  have hPdist : d ≤ Fintype.card A * P.inverseSystematicDistance .left := by
    have h := hLeft ⟨_, LinearMap.mem_ker.mpr (hwP false), LinearMap.mem_ker.mpr (hwP true)⟩
      (P.completeFreeLine_ne_zero .left z hz)
    have hc := P.completeFreeLine_weight_le .left z (Fintype.card A) (fun _ => Finset.card_le_univ _)
    exact h.trans (hc.trans_eq (congrArg (Fintype.card A * ·) hP))
  have hQdist : d ≤ Fintype.card B * Q.inverseSystematicDistance .right := by
    have h := hRight ⟨_, LinearMap.mem_ker.mpr (hwQ false), LinearMap.mem_ker.mpr (hwQ true)⟩
      (Q.completeFreeLine_ne_zero .right x hx)
    have hc := Q.completeFreeLine_weight_le .right x (Fintype.card B) (fun _ => Finset.card_le_univ _)
    exact h.trans (hc.trans_eq (congrArg (Fintype.card B * ·) hQ))
  have hApos : (0 : ℝ) < Fintype.card A := by exact_mod_cast ((Nat.zero_le _).trans_lt hA)
  have hBpos : (0 : ℝ) < Fintype.card B := by exact_mod_cast ((Nat.zero_le _).trans_lt hB)
  simp only [Face, Fintype.card_prod, Nat.cast_mul] at hdist
  constructor
  · apply le_of_mul_le_mul_right _ hApos
    calc
      _ = distance * (Fintype.card A * (Fintype.card B * Fintype.card G)) := by ring
      _ ≤ d := hdist
      _ ≤ (P.inverseSystematicDistance .left : ℝ) * Fintype.card A := by
        rw [mul_comm]
        exact_mod_cast hPdist
  · apply le_of_mul_le_mul_right _ hBpos
    calc
      _ = distance * (Fintype.card A * (Fintype.card B * Fintype.card G)) := by ring
      _ ≤ d := hdist
      _ ≤ (Q.inverseSystematicDistance .right : ℝ) * Fintype.card B := by
        rw [mul_comm]
        exact_mod_cast hQdist

end Lines

/-- Fixed positive proportions of pivot and free labels, with a
proportional systematic distance for the actual solve. -/
structure NativePivotScales {A J G : Type} [Group G] [Fintype A] [Fintype J] [Fintype G]
    [DecidableEq A] [DecidableEq J] [DecidableEq G]
    {L : PairedLabels A G} {H : Matrix J A Bit} (P : SystematicNativePivot L H) (side : PivotSide) (δ : ℝ) : Prop where
  rows_pos : 0 < Fintype.card J
  free_pos : 2 * Fintype.card J < Fintype.card A
  δ_pos : 0 < δ
  distance_lower : δ * Fintype.card G ≤ (P.inverseSystematicDistance side : ℝ)

end

end QLDPCEncoding
