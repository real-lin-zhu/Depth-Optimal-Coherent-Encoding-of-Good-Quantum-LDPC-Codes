import QLDPCEncoding.InPlaceAddition
import QLDPCEncoding.SystematicEncodingCircuit

/-!
# CNOT additions of the systematic line changes

The shear acts on a single line and its two temporary banks. Then the
local change runs independently at each address. Copying and reversing
the computation adds the changed line while restoring the source.
-/

namespace QLDPCEncoding

open CNOTProgram

noncomputable section

variable {A C G : Type} [Group G] [Fintype A] [Fintype C] [Fintype G]
  [DecidableEq A] [DecidableEq C] [DecidableEq G]
variable {L : PairedLabels A G} {H : Matrix C A Bit}

abbrev SyndromeLineBanks (C G : Type) := (C × G) ⊕ (C × G)

namespace SystematicNativePivot

variable (P : SystematicNativePivot L H)

private def lineBankPlacement : Wires (↥P.inputLabels × G) (C × G) ≃ (A × G) ⊕ SyndromeLineBanks C G :=
  (Equiv.sumAssoc _ _ _).symm.trans (P.splitWires.sumCongr (Equiv.refl _))

private theorem run_lineBankPlacement (p : CNOTProgram (↥P.inputLabels × G) (C × G))
    (V : Line (↥P.inputLabels) G →ₗ[Bit] Line C G) (M : Line C G ≃ₗ[Bit] Line C G)
    (hp : ∀ x y w, run p (x, y, w) = (x, y + M.symm (V x), w))
    (shear : Module.End Bit (Line A G))
    (hs : ∀ x, shear x ∘ P.splitWires = updatedLine V M (x ∘ P.splitWires)) (x : Line A G) :
    CNOT.run (CNOT.embedLayers P.lineBankPlacement.toEmbedding p.emit).flatten
      (Sum.elim x (0 : Bits (SyndromeLineBanks C G))) = Sum.elim (shear x) 0 := by
  let e := P.lineBankPlacement
  let input := Sum.elim x (0 : Bits (SyndromeLineBanks C G))
  let x₀ := (x ∘ P.splitWires) ∘ Sum.inl
  let y₀ := (x ∘ P.splitWires) ∘ Sum.inr
  have he := CNOT.run_embedLayers_equiv e p.emit input
  change _ = CNOT.run p.emit.flatten (input ∘ e) at he
  rw [run_emit] at he
  change _ = stateEquiv.symm (run p (stateEquiv (input ∘ e))) at he
  have hstate : stateEquiv (input ∘ e) = (x₀, y₀, 0, 0) := rfl
  rw [hstate, hp] at he
  funext w
  obtain ⟨w, rfl⟩ := e.surjective w
  have h := congrFun he w
  rcases w with i | j | a | b
  · exact h.trans (congrFun (hs x) (Sum.inl i)).symm
  · exact h.trans (congrFun (hs x) (Sum.inr j)).symm
  · exact h
  · exact h

private theorem exists_lineChangeAdder_of_shear (p : CNOTProgram (↥P.inputLabels × G) (C × G))
    (V : Line (↥P.inputLabels) G →ₗ[Bit] Line C G) (M : Line C G ≃ₗ[Bit] Line C G)
    (hp : ∀ x y w, run p (x, y, w) = (x, y + M.symm (V x), w))
    (shear : Module.End Bit (Line A G))
    (hs : ∀ x, shear x ∘ P.splitWires = updatedLine V M (x ∘ P.splitWires)) :
    ∃ a : CleanAddition ((atAddresses P.localChange.val.mulVecLin).comp shear) (SyndromeLineBanks C G),
      a.layers.flatten.length ≤ 2 * (p.gateCount + Fintype.card G * (Fintype.card A ^ 2)) +
        Fintype.card (A × G) ∧ a.layers.length ≤ 2 * (p.length + Fintype.card A ^ 2) + 1 := by
  let T : Module.End Bit (Line A G) := atAddresses P.localChange.val.mulVecLin
  obtain ⟨localLayers, hv, hr, hg, hd⟩ :=
    exists_parallelLocalCircuit (Equiv.prodComm G A) P.localChange T (fun _ _ _ => rfl)
  let inl : A × G ↪ (A × G) ⊕ SyndromeLineBanks C G := ⟨Sum.inl, Sum.inl_injective⟩
  let shearLayers := CNOT.embedLayers P.lineBankPlacement.toEmbedding p.emit
  let layers := shearLayers ++ CNOT.embedLayers inl localLayers
  have hvalid : CNOT.ValidLayers layers := by
    intro layer hmem
    rcases List.mem_append.mp hmem with he | he
    · exact CNOT.embedLayers_valid _ p.emit_valid _ he
    · exact CNOT.embedLayers_valid _ hv _ he
  have hrun (x : Line A G) : CNOT.run layers.flatten (Sum.elim x (0 : Bits (SyndromeLineBanks C G))) =
      Sum.elim ((T.comp shear) x) 0 := by
    simp only [layers, List.flatten_append, CNOT.run_append]
    rw [run_lineBankPlacement P p V M hp shear hs, CNOT.flatten_embedLayers]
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
  have hg' : layers.flatten.length ≤ p.gateCount + Fintype.card G * (Fintype.card A ^ 2) := by
    dsimp only [layers, shearLayers]
    rw [List.flatten_append, List.length_append, CNOT.embedLayers_gateCount,
      CNOTProgram.emit_gateCount, CNOT.embedLayers_gateCount, pow_two]
    exact Nat.add_le_add_left hg _
  have hd' : layers.length ≤ p.length + Fintype.card A ^ 2 := by
    dsimp only [layers, shearLayers]
    rw [List.length_append, CNOT.embedLayers_depth, CNOTProgram.emit_depth,
      CNOT.embedLayers_depth, pow_two]
    exact Nat.add_le_add_left hd _
  have hcount := CleanAddition.ofInPlace_resources (T.comp shear) layers hvalid hrun
  refine ⟨added, ?_, ?_⟩
  · change (CleanAddition.ofInPlace _ layers hvalid hrun).layers.flatten.length ≤ _
    exact hcount.1.le.trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ hg') _)
  · change (CleanAddition.ofInPlace _ layers hvalid hrun).layers.length ≤ _
    exact hcount.2.le.trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ hd') _)

theorem exists_leftChangeAdder (hG : IsPGroup 2 G) (j : ℕ)
    (h : inversePeriodBound G (Fintype.card C) (2 ^ j)) :
    ∃ a : CleanAddition P.leftChange.toLinearMap (SyndromeLineBanks C G),
      a.layers.flatten.length ≤ 2 * ((P.inverseProgram (2 ^ j)).gateCount + Fintype.card G * (Fintype.card A ^ 2)) +
        Fintype.card (A × G) ∧ a.layers.length ≤ 2 * ((P.inverseProgram (2 ^ j)).length + Fintype.card A ^ 2) + 1 := by
  have hl : P.leftChange.toLinearMap = (atAddresses P.localChange.val.mulVecLin).comp (regularLine P.shearUnit.val) := by
    change regularLine (P.localUnit * P.shearUnit).val = _
    rw [Units.val_mul, regularLine_mul]
    congr 1
    exact regularLine_local _
  rw [hl]
  exact exists_lineChangeAdder_of_shear P (P.inverseProgram (2 ^ j))
    (regularLine P.loadBlock) (regularLineUnit P.pivot) (P.run_inverseProgram hG j h) _ P.leftShear_split

theorem exists_rightChangeAdder (hG : IsPGroup 2 G) (j : ℕ)
    (h : inversePeriodBound G (Fintype.card C) (2 ^ j)) :
    ∃ a : CleanAddition P.rightChange.toLinearMap (SyndromeLineBanks C G),
      a.layers.flatten.length ≤ 2 * ((P.inverseProgram (2 ^ j)).gateCount + Fintype.card G * (Fintype.card A ^ 2)) +
        Fintype.card (A × G) ∧ a.layers.length ≤ 2 * ((P.inverseProgram (2 ^ j)).length + Fintype.card A ^ 2) + 1 := by
  let p := rightTranslationInverseAdder P.pivot P.loadBlock (2 ^ j)
  rw [P.rightChange_factors]
  obtain ⟨a, hg, hd⟩ := exists_lineChangeAdder_of_shear P p (rightRegularLine P.loadBlock)
    (rightRegularLineUnit P.pivot) (run_rightTranslationInverseAdder _ _ hG j h) _ P.rightShear_split
  have hc := rightTranslationInverseAdder_same_cost P.pivot P.loadBlock (2 ^ j)
  exact ⟨a, by simpa only [p, hc.1, inverseProgram] using hg, by simpa only [p, hc.2, inverseProgram] using hd⟩

end SystematicNativePivot

end

end QLDPCEncoding
