import QLDPCEncoding.PlacedShears
import QLDPCEncoding.LocalPlan

namespace QLDPCEncoding.PivotPattern
open AdditiveFFT FastLine TailProjection
variable {A I G : Type} [Fintype A] [DecidableEq A] [Fintype I] [DecidableEq I]
    [Group G] [Fintype G] [DecidableEq G] {H J : Matrix I A Bit} {flip : A → A}
    (D : PivotPattern flip H) (E : PivotPattern flip J)
    (p : D.Split) (q : E.Split)
    (m : LocalPlan D.localChange⁻¹) (k : LocalPlan E.localChange)
    (rows : Fin (Fintype.card I) ≃ I) (labels : Fin (Fintype.card A) ≃ A)
    {n : ℕ} (go : Fin n ≃ G) (gen : A → G) (x z : TailImage (I × G))

def rightPlacement (A G : Type) : (A × G) × A ≃ Face A A G :=
  ⟨fun t => (t.1.1,t.2,t.1.2),fun t => ((t.1,t.2.2),t.2.1),fun _ => rfl,fun _ => rfl⟩

def faceSchedule := do
  let sA ← D.shear p rows labels go gen x false
  let sB ← E.shear q rows labels go (fun i => (gen i)⁻¹) z true
  let o := (WireOrder.numbered (finProdFinEquiv.symm.trans (labels.prodCongr go))).toVisitOrder
  let cA := m.spread o (Equiv.prodComm _ _)
  let cB := k.spread o (rightPlacement A G)
  return CNOT.transposeLayers sA ++ (CNOT.transposeLayers cA ++ (sB ++ cB))

set_option maxHeartbeats 900000 in
theorem faceSchedule_spec (L : PairedLabels A G) (hf : L.inverse = flip) (hG : IsPGroup 2 G)
    (hg : ∀ i, gen i = L.generator i) (a b : Cost)
    (ha : Issued x (regularLine ((D.atGroup L hf hG).pivot⁻¹).val) a)
    (hb : Issued z (regularLine ((E.atGroup L.reverseTranslations hf hG).pivot⁻¹).val) b)
    (fa : 2 * Fintype.card (I × G) + a.work ≤ (Fintype.card A - 1) * Fintype.card (A × G))
    (fb : 2 * Fintype.card (I × G) + b.work ≤ (Fintype.card A - 1) * Fintype.card (A × G)) :
    let P := D.atGroup L hf hG
    let Q := E.atGroup L.reverseTranslations hf hG
    let U := translationLayers (translationTerms P.loadBlock)
    let V := rightTranslationLayers (translationTerms Q.loadBlock)
    ∃ layers : List (List (CNOT (Face A A G))),
      faceSchedule D E p q m k rows labels go gen x z = some layers ∧ CNOT.ValidLayers layers ∧
      CNOT.linearRun layers.flatten = (systematicNormalizer P Q).symm.toLinearMap ∧
      layers.flatten.length ≤
        Fintype.card A * (4*a.gates + 2*U.gateCount + 2*Fintype.card (I × G)) +
        Fintype.card A * (4*b.gates + 2*V.gateCount + 2*Fintype.card (I × G)) +
        (Fintype.card A * Fintype.card G) * (Fintype.card A * Fintype.card A) +
        (Fintype.card A * Fintype.card G) * (Fintype.card A * Fintype.card A) ∧
      layers.length ≤
        Fintype.card A * (4*a.depth + 2*U.length + 2) +
        Fintype.card A * (4*b.depth + 2*V.length + 2) +
        Fintype.card A * Fintype.card A + Fintype.card A * Fintype.card A := by
  intro P Q U V
  obtain ⟨sA,ea,hvSA,hrSA,hgSA,hdSA⟩ := D.leftSpec p rows labels go gen x L hf hG hg a ha fa
  obtain ⟨sB,eb,hvSB,hrSB,hgSB,hdSB⟩ := E.rightSpec q rows labels go (fun i => (gen i)⁻¹)
    z L.reverseTranslations hf hG (fun i => congrArg Inv.inv (hg i)) b hb fb
  let o := (WireOrder.numbered (finProdFinEquiv.symm.trans (labels.prodCongr go))).toVisitOrder
  let cA := m.spread o (Equiv.prodComm _ _)
  let cB := k.spread o (rightPlacement A G)
  obtain ⟨hvCA,hrCA,hgCA,hdCA⟩ := m.spread_spec o (Equiv.prodComm _ _)
    (leftLine (atAddresses (P.localChange⁻¹).val.mulVecLin)) (fun _ _ _ => rfl)
  obtain ⟨hvCB,hrCB,hgCB,hdCB⟩ := k.spread_spec o (rightPlacement A G)
    (rightLine (atAddresses Q.localChange.val.mulVecLin)) (fun _ _ _ => rfl)
  have hst : CNOT.linearRun (CNOT.transposeLayers sA).flatten =
      leftLine (transpose (regularLine P.shearUnit.val)) := by
    rw [← CNOT.transpose_linearRun_layers, hrSA, transpose_leftLine]
  have hct : CNOT.linearRun (CNOT.transposeLayers cA).flatten =
      leftLine (transpose (atAddresses (P.localChange⁻¹).val.mulVecLin)) := by
    rw [← CNOT.transpose_linearRun_layers, hrCA, transpose_leftLine]
  let layers := CNOT.transposeLayers sA ++ (CNOT.transposeLayers cA ++ (sB ++ cB))
  refine ⟨layers, ?_, ?_, ?_, ?_, ?_⟩
  · unfold faceSchedule
    rw [ea,eb]
    rfl
  · intro layer hl
    dsimp only [layers] at hl
    simp only [List.mem_append] at hl
    rcases hl with hl | hl | hl | hl
    · exact CNOT.transposeLayers_valid hvSA layer hl
    · exact CNOT.transposeLayers_valid hvCA layer hl
    · exact hvSB layer hl
    · exact hvCB layer hl
  · simp only [layers, List.flatten_append, CNOT.linearRun_append, hst, hct, hrSB]
    rw [hrCB]
    change _ = (rightLine Q.rightChange.toLinearMap).comp
      (leftLine (transpose P.leftChange.symm.toLinearMap))
    rw [Q.rightChange_factors, P.leftChange_inv_factors, transpose_comp, leftLine_comp, rightLine_comp]
    simp only [LinearMap.comp_assoc]
    rfl
  · simp only [layers, List.flatten_append, List.length_append, CNOT.transposeLayers_gateCount]
    simp only [Fintype.card_prod] at hgCA hgCB
    exact (Nat.add_le_add hgSA (Nat.add_le_add hgCA (Nat.add_le_add hgSB hgCB))).trans
      (le_of_eq (by ac_rfl))
  · simp only [layers, List.length_append, CNOT.transposeLayers_depth]
    exact (Nat.add_le_add hdSA (Nat.add_le_add hdCA (Nat.add_le_add hdSB hdCB))).trans
      (le_of_eq (by ac_rfl))

end QLDPCEncoding.PivotPattern
