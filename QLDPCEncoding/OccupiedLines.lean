import QLDPCEncoding.SystematicEncodingCircuit
import QLDPCEncoding.LineSchedule
import QLDPCEncoding.FastLine

namespace QLDPCEncoding.SparseReadout
noncomputable section
variable {I J B W P : Type} [DecidableEq I] [DecidableEq J] [DecidableEq W]
  [DecidableEq B] [DecidableEq P] [Fintype B] [Fintype I] [Fintype J] [Fintype W]

/-- Serialise the lines. The number of lines is fixed by the local code. -/
theorem schedule (lines : Fin (Fintype.card B) ≃ B)
    (left : Fin (Fintype.card I) ≃ I) (right : Fin (Fintype.card J) ≃ J)
    (work : Fin (Fintype.card W) ≃ W) (e : B × (I ⊕ J) ≃ P)
    (V : SparseLayers I J) (M : Bits J ≃ₗ[Bit] Bits J)
    (D : CleanAddition M.symm.toLinearMap W)
    (fit : 2 * Fintype.card J + Fintype.card W ≤
      (Fintype.card B - 1) * (Fintype.card I + Fintype.card J))
    (T : Module.End Bit (Bits P))
    (spec : ∀ x b u, T x (e (b,u)) = updatedLine V.linear M (fun v => x (e (b,v))) u) :
    ∃ L : List (List (CNOT P)), CNOT.ValidLayers L ∧ CNOT.linearRun L.flatten = T ∧
      L.flatten.length = Fintype.card B * (4 * D.layers.flatten.length +
        2 * V.gateCount + 2 * Fintype.card J) ∧
      L.length = Fintype.card B * (4 * D.layers.length + 2 * V.length + 2) := by
  obtain ⟨hv,hr,hg,hd⟩ := scheduleLayers_spec lines left right work e fit
    (circuit V D.layers) (valid V D.layers D.valid) V.linear M (fromClean V D) T spec
  rw [(resources V D.layers).1] at hg
  rw [(resources V D.layers).2] at hd
  exact ⟨_,hv,hr,hg,hd⟩

end
end QLDPCEncoding.SparseReadout

namespace QLDPCEncoding
noncomputable section
open FastLine
variable {A B C D G : Type} [Group G] [Fintype G] [DecidableEq G]
  [Fintype A] [Fintype B] [Fintype C] [Fintype D]
  [DecidableEq A] [DecidableEq B] [DecidableEq C] [DecidableEq D]
  {L : PairedLabels A G} {R : PairedLabels B G} {H : Matrix C A Bit} {J : Matrix D B Bit}
  (P : SystematicNativePivot L H) (Q : SystematicNativePivot R.reverseTranslations J)


theorem FastLine.Implements.rightAction (M : Matrix D D (MonoidAlgebra Bit G))
    {b : Cost} (h : Implements (regularLine M) b) : Implements (rightRegularLine M) b := by
  apply h.renumber ((Equiv.refl D).prodCongr (Equiv.inv G))
  rintro x ⟨i,g⟩
  change regularLine M (reverseAddress x) (i,(g⁻¹)⁻¹) = _
  rw [inv_inv]
  rfl

/-- The two line costs determine a coherent encoder on exactly the face wires. -/
theorem encoderFromLineCosts (a b : Cost)
    (ha : Implements (regularLine (P.pivot⁻¹).val) a)
    (hb : Implements (regularLine (Q.pivot⁻¹).val) b)
    (fa : 2 * Fintype.card (C × G) + a.work ≤ (Fintype.card B - 1) * Fintype.card (A × G))
    (fb : 2 * Fintype.card (D × G) + b.work ≤ (Fintype.card A - 1) * Fintype.card (B × G)) :
    let U := translationLayers (translationTerms P.loadBlock)
    let V := rightTranslationLayers (translationTerms Q.loadBlock)
    ∃ layers : List (List (CNOT (Face A B G))), CNOT.ValidLayers layers ∧
      CNOT.linearRun layers.flatten = (systematicNormalizer P Q).symm.toLinearMap ∧
      layers.flatten.length ≤
        Fintype.card B * (4*a.gates + 2*U.gateCount + 2*Fintype.card (C × G)) +
        Fintype.card A * (4*b.gates + 2*V.gateCount + 2*Fintype.card (D × G)) +
        (Fintype.card B * Fintype.card G) * (Fintype.card A * Fintype.card A) +
        (Fintype.card A * Fintype.card G) * (Fintype.card B * Fintype.card B) ∧
      layers.length ≤
        Fintype.card B * (4*a.depth + 2*U.length + 2) +
        Fintype.card A * (4*b.depth + 2*V.length + 2) +
        Fintype.card A * Fintype.card A + Fintype.card B * Fintype.card B := by
  intro U V
  obtain ⟨X,_,_,dA,ga,da,wa⟩ := ha
  obtain ⟨Y,_,_,dB,gb,db,wb⟩ := FastLine.Implements.rightAction _ hb
  let swap : B × (A × G) ≃ Face A B G :=
    ⟨fun p => (p.2.1,p.1,p.2.2), fun p => (p.2.1,p.1,p.2.2),fun _ => rfl,fun _ => rfl⟩
  obtain ⟨sA,hvSA,hrSA,hgSA,hdSA⟩ := SparseReadout.schedule
    (Fintype.equivFin _).symm (Fintype.equivFin _).symm
    (Fintype.equivFin _).symm (Fintype.equivFin _).symm
    (((Equiv.refl B).prodCongr P.splitWires).trans swap) U (regularLineUnit P.pivot) dA
    (by rw [← Fintype.card_sum, Fintype.card_congr P.splitWires]; exact (Nat.add_le_add_left wa _).trans fa)
    (leftLine (regularLine P.shearUnit.val)) (by
      intro x i u
      unfold U
      rw [translationLayers_regularLine,sum_translationTerms_matrix]
      exact congrFun (P.leftShear_split (fun q => x (q.1,i,q.2))) u)
  obtain ⟨sB,hvSB,hrSB,hgSB,hdSB⟩ := SparseReadout.schedule
    (Fintype.equivFin _).symm (Fintype.equivFin _).symm
    (Fintype.equivFin _).symm (Fintype.equivFin _).symm
    ((Equiv.refl A).prodCongr Q.splitWires) V (rightRegularLineUnit Q.pivot) dB
    (by rw [← Fintype.card_sum, Fintype.card_congr Q.splitWires]; exact (Nat.add_le_add_left wb _).trans fb)
    (rightLine (rightRegularLine Q.shearUnit.val)) (by
      intro x i u
      unfold V
      rw [rightTranslationLayers_regularLine,sum_translationTerms_matrix]
      exact congrFun (Q.rightShear_split (fun q => x (i,q.1,q.2))) u)
  let leftLocal : (B × G) × A ≃ Face A B G := Equiv.prodComm _ _
  let rightLocal : (A × G) × B ≃ Face A B G :=
    { toFun := fun p => (p.1.1, p.2, p.1.2)
      invFun := fun p => ((p.1, p.2.2), p.2.1)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  obtain ⟨cA, hvCA, hrCA, hgCA, hdCA⟩ :=
    exists_parallelLocalCircuit leftLocal P.localChange⁻¹
      (leftLine (atAddresses (P.localChange⁻¹).val.mulVecLin)) (fun _ _ _ => rfl)
  obtain ⟨cB, hvCB, hrCB, hgCB, hdCB⟩ :=
    exists_parallelLocalCircuit rightLocal Q.localChange
      (rightLine (atAddresses Q.localChange.val.mulVecLin)) (fun _ _ _ => rfl)
  have hst : CNOT.linearRun (CNOT.transposeLayers sA).flatten =
      leftLine (transpose (regularLine P.shearUnit.val)) := by
    rw [← CNOT.transpose_linearRun_layers, hrSA, transpose_leftLine]
  have hct : CNOT.linearRun (CNOT.transposeLayers cA).flatten =
      leftLine (transpose (atAddresses (P.localChange⁻¹).val.mulVecLin)) := by
    rw [← CNOT.transpose_linearRun_layers, hrCA, transpose_leftLine]
  let layers := CNOT.transposeLayers sA ++ (CNOT.transposeLayers cA ++ (sB ++ cB))
  refine ⟨layers, ?_, ?_, ?_, ?_⟩
  · intro layer hl
    dsimp only [layers] at hl
    simp only [List.mem_append] at hl
    rcases hl with hl | hl | hl | hl
    · exact CNOT.transposeLayers_valid hvSA layer hl
    · exact CNOT.transposeLayers_valid hvCA layer hl
    · exact hvSB layer hl
    · exact hvCB layer hl
  · simp only [layers, List.flatten_append, CNOT.linearRun_append, hst, hct, hrSB, hrCB]
    change _ = (rightLine Q.rightChange.toLinearMap).comp
      (leftLine (transpose P.leftChange.symm.toLinearMap))
    rw [Q.rightChange_factors, P.leftChange_inv_factors, transpose_comp, leftLine_comp, rightLine_comp]
    simp only [LinearMap.comp_assoc]
  · simp only [layers, List.flatten_append, List.length_append, CNOT.transposeLayers_gateCount, hgSA, hgSB]
    simp only [Fintype.card_prod] at hgCA hgCB
    have h₁ := Nat.mul_le_mul_left (Fintype.card B) ga
    have h₂ := Nat.mul_le_mul_left (Fintype.card A) gb
    simp only [mul_add,mul_left_comm _ 4] at *
    omega
  · simp only [layers, List.length_append, CNOT.transposeLayers_depth, hdSA, hdSB]
    have h₁ := Nat.mul_le_mul_left (Fintype.card B) da
    have h₂ := Nat.mul_le_mul_left (Fintype.card A) db
    simp only [mul_add,mul_left_comm _ 4] at *
    omega

end
end QLDPCEncoding
