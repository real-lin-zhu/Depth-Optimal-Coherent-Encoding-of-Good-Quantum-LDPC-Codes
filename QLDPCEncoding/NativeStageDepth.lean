import QLDPCEncoding.InPlaceAddition
import QLDPCEncoding.OrbitGateBound

/-!
# Depth of successive native line stages
-/

namespace QLDPCEncoding

open QEC.Coding QEC.Coding.PauliSymplectic QEC.Coding.StabilizerCode

noncomputable section

variable {A B C D E F G : Type} [Group G]
  [Fintype A] [Fintype B] [Fintype C] [Fintype D] [Fintype E] [Fintype F] [Fintype G]
  [DecidableEq A] [DecidableEq B] [DecidableEq C] [DecidableEq D] [DecidableEq G]

omit [Group G] in
private theorem padLine_unit {S : Finset A} (a : S) (g : G) :
    padLine S (Pi.single (a, g) (1 : Bit)) = Pi.single (a.val, g) 1 := by
  funext ⟨i, x⟩
  rw [padLine_apply]
  split
  · rename_i hi
    have he : (⟨i, hi⟩ : S) = a ↔ i = a.val := Subtype.ext_iff
    simp only [Pi.single_apply, Prod.mk.injEq, he]
  · rename_i hi
    have hne : (i, x) ≠ (a.val, g) := by
      intro he
      have hc : i = a.val := congrArg Prod.fst he
      exact hi (hc.symm ▸ a.property)
    rw [Pi.single_apply, if_neg hne]

omit [Group G] [Fintype A] [Fintype B] [Fintype G] in
private theorem leftLine_unit (T : Module.End Bit (Line A G)) (a : A) (b : B) (g : G) :
    leftLine T (Pi.single (a, b, g) 1) = placeColumn b (T (Pi.single (a, g) 1)) := by
  funext ⟨i, j, x⟩
  rw [leftLine_apply, placeColumn]
  by_cases hj : j = b
  · subst j
    have he : (fun p : A × G => (Pi.single (a, b, g) 1 : Bits (Face A B G)) (p.1, b, p.2)) =
        Pi.single (a, g) 1 := by
      funext ⟨k, y⟩
      simp [Pi.single_apply, Prod.mk.injEq]
    rw [he, if_pos rfl]
  · have he : (fun p : A × G => (Pi.single (a, b, g) 1 : Bits (Face A B G)) (p.1, j, p.2)) = 0 := by
      funext ⟨k, y⟩
      simp [Prod.mk.injEq, hj]
    rw [he, map_zero, if_neg hj]
    rfl

omit [Group G] [Fintype A] [Fintype B] [Fintype G] in
private theorem rightLine_unit (T : Module.End Bit (Line B G)) (a : A) (b : B) (g : G) :
    rightLine T (Pi.single (a, b, g) 1) = placeRow a (T (Pi.single (b, g) 1)) := by
  funext ⟨i, j, x⟩
  rw [rightLine_apply, placeRow]
  by_cases hi : i = a
  · subst i
    have he : (fun p : B × G => (Pi.single (a, b, g) 1 : Bits (Face A B G)) (a, p.1, p.2)) =
        Pi.single (b, g) 1 := by
      funext ⟨k, y⟩
      simp [Pi.single_apply, Prod.mk.injEq]
    rw [he, if_pos rfl]
  · have he : (fun p : B × G => (Pi.single (a, b, g) 1 : Bits (Face A B G)) (i, p.1, p.2)) = 0 := by
      funext ⟨k, y⟩
      simp [Prod.mk.injEq, hi]
    rw [he, map_zero, if_neg hi]
    rfl

private theorem reverseLayers_linearRun {W : Type} [Fintype W] [DecidableEq W]
    (layers : List (List (CNOT W))) (T : Bits W ≃ₗ[Bit] Bits W)
    (h : CNOT.linearRun layers.flatten = T.toLinearMap) :
    CNOT.linearRun (CNOT.reverseLayers layers).flatten = T.symm.toLinearMap := by
  apply LinearMap.ext
  intro x
  have hx : CNOT.run layers.flatten (T.symm x) = x := by
    rw [← CNOT.linearRun_apply, h]
    exact T.apply_symm_apply x
  rw [CNOT.linearRun_apply, CNOT.flatten_reverseLayers]
  calc
    _ = CNOT.run layers.flatten.reverse (CNOT.run layers.flatten (T.symm x)) := congrArg _ hx.symm
    _ = _ := CNOT.run_reverse_run _ _

omit [DecidableEq G] in
private theorem lineFreeLabel_exists {K : Type} [Fintype K] [DecidableEq K]
    {L : PairedLabels A G} {H : Matrix K A Bit} (P : SystematicNativePivot L H)
    (h : 2 * Fintype.card K < Fintype.card A) : Nonempty P.lineFreeLabels := by
  rw [← Fintype.card_pos_iff, P.card_lineFreeLabels]
  exact Nat.sub_pos_of_lt h

variable {L : PairedLabels A G} {R : PairedLabels B G} {H : Matrix C A Bit} {J : Matrix D B Bit}

set_option maxHeartbeats 1200000 in
/-- A left stage implementing the inverse transpose of the left change
spreads a free Z, and the right stage completing the right change spreads
a free X. Each stage therefore pays its own support-depth lower bound. -/
theorem nativeSequentialLine_depth_lower (N : NativeNormalization L R H J)
    (P : SystematicNativePivot L H) (Q : SystematicNativePivot R.reverseTranslations J)
    (KA : Module.Basis E Bit (LinearMap.ker H.mulVecLin)) (KB : Module.Basis F Bit (LinearMap.ker J.mulVecLin))
    (hA : 2 * Fintype.card C < Fintype.card A) (hB : 2 * Fintype.card D < Fintype.card B) {dX dZ : ℕ}
    (hdX : CSSXLogicalMinimumDistance (nativeZChecks L R H J KA) (nativeXChecks L R H J KB) dX)
    (hdZ : CSSZLogicalMinimumDistance (nativeZChecks L R H J KA) (nativeXChecks L R H J KB) dZ)
    (left right : List (List (CNOT (Face A B G)))) (hvLeft : CNOT.ValidLayers left) (hvRight : CNOT.ValidLayers right)
    (hLeft : CNOT.linearRun left.flatten = leftLine (transpose P.leftChange.symm.toLinearMap))
    (hRight : CNOT.linearRun right.flatten = rightLine Q.rightChange.toLinearMap) :
    Nat.clog 2 dZ + Nat.clog 2 dX ≤ (left ++ right).length := by
  obtain ⟨a⟩ := lineFreeLabel_exists P hA
  obtain ⟨b⟩ := lineFreeLabel_exists Q hB
  obtain ⟨a'⟩ : Nonempty N.left.separated.freeLabels := by
    rw [← Fintype.card_pos_iff, Fintype.card_coe, SeparatedEndpoints.freeLabels,
      Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
      Finset.card_union_of_disjoint N.left.separated.disjoint, N.left.card_pivot, N.left.card_pivot, ← two_mul]
    exact Nat.sub_pos_of_lt hA
  obtain ⟨b'⟩ : Nonempty N.right.separated.freeLabels := by
    rw [← Fintype.card_pos_iff, Fintype.card_coe, SeparatedEndpoints.freeLabels,
      Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
      Finset.card_union_of_disjoint N.right.separated.disjoint, N.right.card_pivot, N.right.card_pivot, ← two_mul]
    exact Nat.sub_pos_of_lt hB
  let i : Face A B G := (a.val, b.val, 1)
  let z : Line P.lineFreeLabels G := Pi.single (a, 1) 1
  let x : Line Q.lineFreeLabels G := Pi.single (b, 1) 1
  have hEndpointZ (j : Bool) : L.leftEndpoint H j (P.completeFreeLine .left z) = 0 := by
    funext ⟨c, g⟩
    exact (regularLine_endpointBlock_apply L H j _ c g).symm.trans
      (congrFun (P.completeFreeLine_endpoint .left z j) (c, g))
  have hEndpointX (j : Bool) : R.rightEndpoint J j (Q.completeFreeLine .right x) = 0 := by
    rw [rightEndpoint_eq_regularBlock]
    exact Q.completeFreeLine_endpoint .right x j
  let vz : (endpointLineCode (L.leftEndpoint H)).carrier :=
    ⟨_, LinearMap.mem_ker.mpr (hEndpointZ false), LinearMap.mem_ker.mpr (hEndpointZ true)⟩
  let vx : (endpointLineCode (R.rightEndpoint J)).carrier :=
    ⟨_, LinearMap.mem_ker.mpr (hEndpointX false), LinearMap.mem_ker.mpr (hEndpointX true)⟩
  obtain ⟨hzKer, hzLog⟩ := N.placeColumn_nativeLogical KA KB b' vz
    (P.completeFreeLine_ne_zero .left z (unit_word_ne_zero (a, (1 : G))))
  obtain ⟨hxKer, hxLog⟩ := N.placeRow_nativeLogical KA KB a' vx
    (Q.completeFreeLine_ne_zero .right x (unit_word_ne_zero (b, (1 : G))))
  obtain ⟨_, _, _, _, hZmin⟩ := hdZ
  obtain ⟨_, _, _, _, hXmin⟩ := hdX
  have hZ := hZmin _ hzKer hzLog
  have hX := hXmin _ hxKer hxLog
  rw [hammingWeight_placeColumn] at hZ
  rw [hammingWeight_placeRow] at hX
  let leftZ := CNOT.transposeLayers (CNOT.reverseLayers left)
  have hvZ : CNOT.ValidLayers leftZ := CNOT.transposeLayers_valid (CNOT.reverseLayers_valid hvLeft)
  have hZrun : CNOT.linearRun leftZ.flatten = leftLine P.leftChange.toLinearMap := by
    let T := leftEquiv (B := B) (transposeEquiv P.leftChange.symm)
    have he := reverseLayers_linearRun left T hLeft
    change CNOT.linearRun (CNOT.reverseLayers left).flatten = leftLine (transpose P.leftChange.toLinearMap) at he
    dsimp only [leftZ]
    rw [← CNOT.transpose_linearRun_layers, he, transpose_leftLine, transpose_transpose]
  have hZspread : dZ ≤ HammingWeight (CNOT.run leftZ.flatten (Pi.single i 1)) := by
    dsimp only [i]
    rw [← CNOT.linearRun_apply, hZrun, leftLine_unit, hammingWeight_placeColumn, ← padLine_unit a (1 : G)]
    exact hZ
  have hXspread : dX ≤ HammingWeight (CNOT.run right.flatten (Pi.single i 1)) := by
    dsimp only [i]
    rw [← CNOT.linearRun_apply, hRight, rightLine_unit, hammingWeight_placeRow, ← padLine_unit b (1 : G)]
    exact hX
  have h := Nat.add_le_add (CNOT.depth_of_unit_word_spread leftZ hvZ i dZ hZspread)
    (CNOT.depth_of_unit_word_spread right hvRight i dX hXspread)
  simpa only [leftZ, CNOT.transposeLayers_depth, CNOT.reverseLayers, List.length_map,
    List.length_reverse, List.length_append] using h

end

end QLDPCEncoding
