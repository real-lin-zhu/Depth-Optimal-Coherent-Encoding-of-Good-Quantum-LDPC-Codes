import QLDPCEncoding.StageEncoder
import QLDPCEncoding.InPlaceAddition

namespace QLDPCEncoding
open FastLine
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 1200000
noncomputable section

variable {A C G : Type} [Group G] [Fintype A] [Fintype C] [Fintype G]
  [DecidableEq A] [DecidableEq C] [DecidableEq G]
variable {L : PairedLabels A G} {H : Matrix C A Bit}

abbrev SyndromeLineBanks (A C G : Type) := AdditionWires (C × G) (C × G) (Face A A G)

theorem FastLine.Implements.pad {I W : Type} [DecidableEq I] [Fintype I] [DecidableEq W] [Fintype W]
    {T : Endomorphism I} {c : Cost} (h : Implements T c) (hw : c.work ≤ Fintype.card W) :
    ∃ D : CleanAddition T W, D.layers.flatten.length ≤ c.gates ∧ D.layers.length ≤ c.depth := by
  obtain ⟨U,_,_,D,hg,hd,hu⟩ := h
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le (hu.trans hw)
  let i := Function.Embedding.refl I
  exact ⟨D.onSubregisters i e,(D.onSubregisters_resources i e).1.le.trans hg,
    (D.onSubregisters_resources i e).2.le.trans hd⟩

namespace SystematicNativePivot
variable (P : SystematicNativePivot L H)
local notation "W" => SyndromeLineBanks A C G
local notation "Y" => C × G

private def lineBankPlacement : AdditionWires (↥P.inputLabels × G) Y W ≃ (A × G) ⊕ W :=
  (Equiv.sumAssoc _ _ _).symm.trans (P.splitWires.sumCongr (Equiv.refl _))

private theorem run_lineBankPlacement
    (p : List (List (CNOT (AdditionWires (↥P.inputLabels × G) Y W))))
    (V : Line (↥P.inputLabels) G →ₗ[Bit] Line C G) (M : Line C G ≃ₗ[Bit] Line C G)
    (hp : ∀ x y w, CNOT.run p.flatten (additionWord x y w) = additionWord x (y + M.symm (V x)) w)
    (shear : Module.End Bit (Line A G))
    (hs : ∀ x, shear x ∘ P.splitWires = updatedLine V M (x ∘ P.splitWires)) (x : Line A G) :
    CNOT.run (CNOT.embedLayers P.lineBankPlacement.toEmbedding p).flatten
      (Sum.elim x (0 : Bits W)) = Sum.elim (shear x) 0 := by
  let e := P.lineBankPlacement
  let input := Sum.elim x (0 : Bits W)
  let x₀ := (x ∘ P.splitWires) ∘ Sum.inl
  let y₀ := (x ∘ P.splitWires) ∘ Sum.inr
  have he := CNOT.run_embedLayers_equiv e p input
  have eq : input ∘ e = additionWord x₀ y₀ 0 := by
    funext w
    rcases w with i | j | a <;> rfl
  rw [eq,hp] at he
  funext w
  obtain ⟨w, rfl⟩ := e.surjective w
  have h := congrFun he w
  rcases w with i | j | a
  · exact h.trans (congrFun (hs x) (Sum.inl i)).symm
  · exact h.trans (congrFun (hs x) (Sum.inr j)).symm
  · exact h

private theorem changeAdder
    (p : List (List (CNOT (AdditionWires (↥P.inputLabels × G) Y W)))) (hp : CNOT.ValidLayers p)
    (V : Line (↥P.inputLabels) G →ₗ[Bit] Line C G) (M : Line C G ≃ₗ[Bit] Line C G)
    (hrunP : ∀ x y w, CNOT.run p.flatten (additionWord x y w) = additionWord x (y + M.symm (V x)) w)
    (shear : Module.End Bit (Line A G))
    (hs : ∀ x, shear x ∘ P.splitWires = updatedLine V M (x ∘ P.splitWires)) :
    ∃ a : CleanAddition ((atAddresses P.localChange.val.mulVecLin).comp shear) W,
      a.layers.flatten.length ≤ 2 * (p.flatten.length + Fintype.card G * (Fintype.card A ^ 2)) +
        Fintype.card (A × G) ∧ a.layers.length ≤ 2 * (p.length + Fintype.card A ^ 2) + 1 := by
  let T : Module.End Bit (Line A G) := atAddresses P.localChange.val.mulVecLin
  obtain ⟨localLayers, hv, hr, hg, hd⟩ :=
    exists_parallelLocalCircuit (Equiv.prodComm G A) P.localChange T (fun _ _ _ => rfl)
  let inl : A × G ↪ (A × G) ⊕ SyndromeLineBanks A C G := ⟨Sum.inl, Sum.inl_injective⟩
  let shearLayers := CNOT.embedLayers P.lineBankPlacement.toEmbedding p
  let layers := shearLayers ++ CNOT.embedLayers inl localLayers
  have hvalid : CNOT.ValidLayers layers := by
    intro layer hmem
    rcases List.mem_append.mp hmem with he | he
    · exact CNOT.embedLayers_valid _ hp _ he
    · exact CNOT.embedLayers_valid _ hv _ he
  have hrun (x : Line A G) : CNOT.run layers.flatten (Sum.elim x (0 : Bits (SyndromeLineBanks A C G))) =
      Sum.elim ((T.comp shear) x) 0 := by
    simp only [layers, List.flatten_append, CNOT.run_append]
    rw [run_lineBankPlacement P p V M hrunP shear hs, CNOT.flatten_embedLayers]
    have he := CNOT.run_embed inl localLayers.flatten (Sum.elim (shear x) 0)
    change _ = CNOT.run localLayers.flatten (shear x) at he
    rw [← CNOT.linearRun_apply localLayers.flatten (shear x), hr] at he
    funext w
    cases w with
    | inl q => exact congrFun he q
    | inr q =>
      apply CNOT.run_embed_off
      rintro ⟨a, ha⟩
      exact Sum.inl_ne_inr ha
  let added := CleanAddition.ofInPlace (T.comp shear) layers hvalid hrun
  have hg' : layers.flatten.length ≤ p.flatten.length + Fintype.card G * (Fintype.card A ^ 2) := by
    dsimp only [layers, shearLayers]
    rw [List.flatten_append, List.length_append, CNOT.embedLayers_gateCount,
      CNOT.embedLayers_gateCount, pow_two]
    exact Nat.add_le_add_left hg _
  have hd' : layers.length ≤ p.length + Fintype.card A ^ 2 := by
    dsimp only [layers, shearLayers]
    rw [List.length_append, CNOT.embedLayers_depth,
      CNOT.embedLayers_depth, pow_two]
    exact Nat.add_le_add_left hd _
  have hcount := CleanAddition.ofInPlace_resources (T.comp shear) layers hvalid hrun
  refine ⟨added, ?_, ?_⟩
  · change (CleanAddition.ofInPlace _ layers hvalid hrun).layers.flatten.length ≤ _
    exact hcount.1.le.trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ hg') _)
  · change (CleanAddition.ofInPlace _ layers hvalid hrun).layers.length ≤ _
    exact hcount.2.le.trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ hd') _)


def changeGateBound (a : Cost) : ℕ :=
  2*(4*a.gates + 2*((translationTerms P.loadBlock).length*Fintype.card G) +
    2*Fintype.card Y + Fintype.card G*Fintype.card A^2) + Fintype.card (A × G)

def changeDepthBound (a : Cost) : ℕ :=
  2*(4*a.depth + 2*(translationTerms P.loadBlock).length + 2 + Fintype.card A^2)+1

theorem leftChangeAdder {a : Cost} (ha : Implements (regularLine (P.pivot⁻¹).val) a)
    (hw : a.work ≤ Fintype.card (Face A A G)) :
    ∃ D : CleanAddition P.leftChange.toLinearMap W,
      D.layers.flatten.length ≤ P.changeGateBound a ∧ D.layers.length ≤ P.changeDepthBound a := by
  obtain ⟨D,hg,hd⟩ := ha.pad hw
  let V := translationLayers (translationTerms P.loadBlock)
  let M := regularLineUnit P.pivot
  have hl : P.leftChange.toLinearMap = (atAddresses P.localChange.val.mulVecLin).comp (regularLine P.shearUnit.val) := by
    change regularLine (P.localUnit * P.shearUnit).val = _
    rw [Units.val_mul, regularLine_mul]
    congr 1
    exact regularLine_local _
  rw [hl]
  obtain ⟨B,hu,hv⟩ := P.changeAdder (SparseReadout.circuit V D.layers)
    (SparseReadout.valid V D.layers D.valid) V.linear M (SparseReadout.fromClean V D)
    (regularLine P.shearUnit.val) (by
      unfold V
      rw [translationLayers_regularLine,sum_translationTerms_matrix]
      exact P.leftShear_split)
  rw [(SparseReadout.resources V D.layers).1] at hu
  rw [(SparseReadout.resources V D.layers).2] at hv
  unfold V at hu hv
  rw [translationLayers_gateCount] at hu
  rw [translationLayers_length] at hv
  exact ⟨B,hu.trans (by unfold changeGateBound; gcongr),hv.trans (by unfold changeDepthBound; gcongr)⟩

theorem rightChangeAdder {a : Cost} (ha : Implements (regularLine (P.pivot⁻¹).val) a)
    (hw : a.work ≤ Fintype.card (Face A A G)) :
    ∃ D : CleanAddition P.rightChange.toLinearMap W,
      D.layers.flatten.length ≤ P.changeGateBound a ∧ D.layers.length ≤ P.changeDepthBound a := by
  obtain ⟨D,hg,hd⟩ := (Implements.rightAction _ ha).pad hw
  let V := rightTranslationLayers (translationTerms P.loadBlock)
  let M := rightRegularLineUnit P.pivot
  rw [P.rightChange_factors]
  obtain ⟨B,hu,hv⟩ := P.changeAdder (SparseReadout.circuit V D.layers)
    (SparseReadout.valid V D.layers D.valid) V.linear M (SparseReadout.fromClean V D)
    (rightRegularLine P.shearUnit.val) (by
      unfold V
      rw [rightTranslationLayers_regularLine,sum_translationTerms_matrix]
      exact P.rightShear_split)
  rw [(SparseReadout.resources V D.layers).1] at hu
  rw [(SparseReadout.resources V D.layers).2] at hv
  unfold V at hu hv
  rw [rightTranslationLayers_gateCount,translationLayers_gateCount] at hu
  rw [rightTranslationLayers_length] at hv
  exact ⟨B,hu.trans (by unfold changeGateBound; gcongr),hv.trans (by unfold changeDepthBound; gcongr)⟩

end SystematicNativePivot
end
end QLDPCEncoding
