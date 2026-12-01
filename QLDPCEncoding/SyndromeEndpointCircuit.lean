import QLDPCEncoding.NativeSyndromeLifts
import QLDPCEncoding.NativeSyndromePivotCircuit
import QLDPCEncoding.SyndromeLineChangeCircuit

/-!
# A clean CNOT addition for one endpoint lift

Solve the selected pivot, copy it onto its physical labels, and apply
the systematic line change. Both intermediate words are cleared.
-/

namespace QLDPCEncoding

open CNOTProgram

noncomputable section

set_option synthInstance.maxSize 1024
set_option maxHeartbeats 1000000

variable {A C G : Type} [Group G] [Fintype A] [Fintype C] [Fintype G]
  [DecidableEq A] [DecidableEq C] [DecidableEq G]
variable {L : PairedLabels A G} {H : Matrix C A Bit}

abbrev SyndromeEndpointWorkspace (A C G : Type) :=
  (A × G) ⊕ (((C × G) ⊕ (SyndromeLineBanks C G ⊕ Empty)) ⊕ SyndromeLineBanks C G)

namespace SystematicNativePivot

variable (P : SystematicNativePivot L H)

private def pivotPadding (i : Bool) : Line C G →ₗ[Bit] Line A G :=
  (padLine (P.pivotLabels i)).comp (relabelLine (P.pivotLabelEquiv i)).toLinearMap

private def pivotAddress (i : Bool) : (C × G) ↪ (A × G) :=
  ⟨fun p => (P.pivotEmbedding i p.1, p.2), by
    intro p q h
    exact Prod.ext ((P.pivotEmbedding i).injective (congrArg Prod.fst h))
      (congrArg (fun u : A × G => u.2) h)⟩

private theorem pivotPadding_on (i : Bool) (x : Line C G) (p : C × G) :
    P.pivotPadding i x (P.pivotAddress i p) = x p := by
  rcases p with ⟨c, g⟩
  let a := P.pivotLabelEquiv i c
  change padLine (P.pivotLabels i) (relabelLine (P.pivotLabelEquiv i) x) (a.val, g) = x (c, g)
  rw [padLine_apply, dif_pos a.property, relabelLine_apply]
  exact congrArg (fun b => x (b, g)) ((P.pivotLabelEquiv i).symm_apply_apply c)

private theorem pivotPadding_off (i : Bool) (x : Line C G) (p : A × G) (h : p ∉ Set.range (P.pivotAddress i)) :
    P.pivotPadding i x p = 0 := by
  rcases p with ⟨a, g⟩
  have ha : a ∉ P.pivotLabels i := by
    intro hp
    obtain ⟨c, _, hc⟩ := Finset.mem_map.mp hp
    exact h ⟨(c, g), Prod.ext hc rfl⟩
  exact dif_neg ha

private def pivotCopyPlacement (i : Bool) : GatePlacement (C × G) (C × G) ((C × G) ⊕ (A × G)) where
  control := ⟨Sum.inl, Sum.inl_injective⟩
  target := (P.pivotAddress i).trans ⟨Sum.inr, Sum.inr_injective⟩
  separate := fun _ _ => Sum.inl_ne_inr

private theorem run_pivotCopy (i : Bool) (x : Line C G) (y : Line A G) :
    CNOT.run ((P.pivotCopyPlacement i).emit (Matching.ofEquiv (Equiv.refl (C × G)))) (Sum.elim x y) =
      Sum.elim x (y + P.pivotPadding i x) := by
  let place := P.pivotCopyPlacement i
  let m := Matching.ofEquiv (Equiv.refl (C × G))
  funext q
  cases q with
  | inl p =>
    apply GatePlacement.run_emit_off_target
    intro j
    exact Sum.inr_ne_inl
  | inr q =>
    by_cases h : q ∈ Set.range (P.pivotAddress i)
    · obtain ⟨p, rfl⟩ := h
      change CNOT.run (place.emit m) (Sum.elim x y) (place.target p) =
        y (P.pivotAddress i p) + P.pivotPadding i x (P.pivotAddress i p)
      rw [GatePlacement.run_emit_target, P.pivotPadding_on]
      exact congrArg (y (P.pivotAddress i p) + ·) (congrFun (Matching.linear_ofEquiv (Equiv.refl (C × G)) x) p)
    · change _ = y q + P.pivotPadding i x q
      rw [P.pivotPadding_off i x q h, add_zero]
      apply GatePlacement.run_emit_off_target
      intro p he
      exact h ⟨p, Sum.inr.inj he⟩

private def pivotPaddingAdder (i : Bool) : CleanAddition (P.pivotPadding i) Empty :=
  let place := P.pivotCopyPlacement i
  let m := Matching.ofEquiv (Equiv.refl (C × G))
  CleanAddition.ofTwoRegisters [place.emit m] (by
    intro layer hl
    obtain rfl := List.mem_singleton.mp hl
    exact List.Pairwise.imp_of_mem (fun ha hb hne => place.emitted_gates_disjoint _ ha hb hne)
      (place.emit_nodup _)) (by
    intro x y
    simpa only [List.flatten_cons, List.flatten_nil, List.append_nil] using P.run_pivotCopy i x y)

private theorem pivotPaddingAdder_resources (i : Bool) :
    (P.pivotPaddingAdder i).layers.flatten.length = Fintype.card (C × G) ∧
      (P.pivotPaddingAdder i).layers.length = 1 := by
  simp only [pivotPaddingAdder, CleanAddition.ofTwoRegisters, CNOT.embedLayers_gateCount, CNOT.embedLayers_depth]
  simp

private def identityBankProgram : CNOTProgram (C × G) (C × G) :=
  let m := Matching.ofEquiv (Equiv.refl (C × G))
  [.load m, .read true, .load m, .read true]

private theorem run_identityBankProgram (x y : Line C G) (w : Line C G × Line C G) :
    run identityBankProgram (x, y, w) = (x, y + x, w) := by
  rcases w with ⟨u, v⟩
  simp only [identityBankProgram, run_cons, run_nil, Layer.apply, Matching.linear_ofEquiv, Equiv.refl_symm,
    Equiv.refl_apply, Function.comp_id]
  simp [add_assoc, add_left_comm, add_comm, binary_add_self] <;>
    rw [← add_assoc, binary_add_self, zero_add]

private def leftSolve (i : Bool) : Module.End Bit (Line C G) :=
  if i then (regularLineUnit P.pivot).symm.toLinearMap else LinearMap.id

private def rightSolve (i : Bool) : Module.End Bit (Line C G) :=
  if i then (rightRegularLineUnit P.pivot).symm.toLinearMap else LinearMap.id

private theorem leftSyndromeLift_eq (i : Bool) :
    P.leftSyndromeLift i = P.leftChange.toLinearMap.comp ((P.pivotPadding i).comp (P.leftSolve i)) := by
  cases i <;> rfl

private theorem rightSyndromeLift_eq (L₀ : PairedLabels A G) (Q : SystematicNativePivot L₀.reverseTranslations H)
    (i : Bool) : Q.rightSyndromeLift i = Q.rightChange.toLinearMap.comp ((Q.pivotPadding i).comp (Q.rightSolve i)) := by
  cases i <;> rfl

private theorem exists_bankAdder_of_bounds (M : Module.End Bit (Line C G)) (p : CNOTProgram (C × G) (C × G))
    (h : ∀ x y w, run p (x, y, w) = (x, y + M x, w)) (size dep : ℕ)
    (hg : p.gateCount ≤ size) (hd : p.length ≤ dep) :
    ∃ a : CleanAddition M (SyndromeLineBanks C G), a.layers.flatten.length ≤ size ∧ a.layers.length ≤ dep := by
  have hc := CleanAddition.ofBankProgram_resources p h
  exact ⟨CleanAddition.ofBankProgram p h, hc.1.le.trans hg, hc.2.le.trans hd⟩

private theorem rightPivot_same_count (T : ℕ) :
    (P.rightSyndromePivotProgram T).gateCount = (P.syndromePivotProgram T).gateCount ∧
      (P.rightSyndromePivotProgram T).length = (P.syndromePivotProgram T).length :=
  rightTranslationInverseAdder_same_cost (I := C) P.pivot 1 T

private theorem exists_identitySolveAdder (T : ℕ) :
    ∃ a : CleanAddition (LinearMap.id : Module.End Bit (Line C G)) (SyndromeLineBanks C G),
      a.layers.flatten.length ≤ (P.syndromePivotProgram T).gateCount + 4 * Fintype.card (C × G) ∧
      a.layers.length ≤ (P.syndromePivotProgram T).length + 4 := by
  let p := identityBankProgram (C := C) (G := G)
  let a := CleanAddition.ofBankProgram (T := LinearMap.id) p run_identityBankProgram
  have hc := CleanAddition.ofBankProgram_resources (T := LinearMap.id) p run_identityBankProgram
  refine ⟨a, ?_, ?_⟩
  · rw [show a.layers.flatten.length = p.gateCount from hc.1]
    simp [p, identityBankProgram, Layer.gateCount] <;> omega
  · rw [show a.layers.length = p.length from hc.2]
    simp [p, identityBankProgram]

private theorem exists_leftSolveAdder (i : Bool) (hG : IsPGroup 2 G) (j : ℕ)
    (h : inversePeriodBound G (Fintype.card C) (2 ^ j)) :
    ∃ a : CleanAddition (P.leftSolve i) (SyndromeLineBanks C G),
      a.layers.flatten.length ≤ (P.syndromePivotProgram (2 ^ j)).gateCount + 4 * Fintype.card (C × G) ∧
      a.layers.length ≤ (P.syndromePivotProgram (2 ^ j)).length + 4 := by
  cases i with
  | false =>
    change ∃ a : CleanAddition LinearMap.id (SyndromeLineBanks C G), _
    exact P.exists_identitySolveAdder (2 ^ j)
  | true =>
    change ∃ a : CleanAddition (regularLineUnit P.pivot).symm.toLinearMap (SyndromeLineBanks C G), _
    exact exists_bankAdder_of_bounds _ _ (P.run_syndromePivotProgram hG j h) _ _
      (Nat.le_add_right _ _) (Nat.le_add_right _ _)

private theorem exists_rightSolveAdder (i : Bool) (hG : IsPGroup 2 G) (j : ℕ)
    (h : inversePeriodBound G (Fintype.card C) (2 ^ j)) :
    ∃ a : CleanAddition (P.rightSolve i) (SyndromeLineBanks C G),
      a.layers.flatten.length ≤ (P.syndromePivotProgram (2 ^ j)).gateCount + 4 * Fintype.card (C × G) ∧
      a.layers.length ≤ (P.syndromePivotProgram (2 ^ j)).length + 4 := by
  cases i with
  | false =>
    change ∃ a : CleanAddition LinearMap.id (SyndromeLineBanks C G), _
    exact P.exists_identitySolveAdder (2 ^ j)
  | true =>
    change ∃ a : CleanAddition (rightRegularLineUnit P.pivot).symm.toLinearMap (SyndromeLineBanks C G), _
    have hc := P.rightPivot_same_count (2 ^ j)
    exact exists_bankAdder_of_bounds _ _ (P.run_rightSyndromePivotProgram hG j h) _ _
      (hc.1.le.trans (Nat.le_add_right _ _)) (hc.2.le.trans (Nat.le_add_right _ _))

/-- The bound accounts for both intermediate computations and their uncomputation. -/
def syndromeEndpointGateBound (T : ℕ) : ℕ :=
  4 * ((P.syndromePivotProgram T).gateCount + 4 * Fintype.card (C × G)) + 2 * Fintype.card (C × G) +
    (2 * ((P.inverseProgram T).gateCount + Fintype.card G * (Fintype.card A ^ 2)) + Fintype.card (A × G))

def syndromeEndpointDepthBound (T : ℕ) : ℕ :=
  4 * ((P.syndromePivotProgram T).length + 4) + 2 + (2 * ((P.inverseProgram T).length + Fintype.card A ^ 2) + 1)

private theorem exists_syndromeEndpointAdder_of_stages (i : Bool) (T : ℕ)
    (S : Module.End Bit (Line C G)) (Q : Module.End Bit (Line A G))
    (a : CleanAddition S (SyndromeLineBanks C G)) (b : CleanAddition Q (SyndromeLineBanks C G))
    (hga : a.layers.flatten.length ≤ (P.syndromePivotProgram T).gateCount + 4 * Fintype.card (C × G))
    (hda : a.layers.length ≤ (P.syndromePivotProgram T).length + 4)
    (hgb : b.layers.flatten.length ≤ 2 * ((P.inverseProgram T).gateCount + Fintype.card G * (Fintype.card A ^ 2)) +
      Fintype.card (A × G)) (hdb : b.layers.length ≤ 2 * ((P.inverseProgram T).length + Fintype.card A ^ 2) + 1) :
    ∃ c : CleanAddition (Q.comp ((P.pivotPadding i).comp S)) (SyndromeEndpointWorkspace A C G),
      c.layers.flatten.length ≤ P.syndromeEndpointGateBound T ∧ c.layers.length ≤ P.syndromeEndpointDepthBound T := by
  let pad := P.pivotPaddingAdder i
  have hp := P.pivotPaddingAdder_resources i
  have h₂ := a.compose_resources pad
  have h₃ := (a.compose pad).compose_resources b
  refine ⟨(a.compose pad).compose b, ?_, ?_⟩
  · rw [h₃.1, h₂.1, hp.1, syndromeEndpointGateBound]
    omega
  · rw [h₃.2, h₂.2, hp.2, syndromeEndpointDepthBound]
    omega

theorem exists_leftSyndromeEndpointAdder (i : Bool) (hG : IsPGroup 2 G) (j : ℕ)
    (h : inversePeriodBound G (Fintype.card C) (2 ^ j)) :
    ∃ a : CleanAddition (P.leftSyndromeLift i) (SyndromeEndpointWorkspace A C G),
      a.layers.flatten.length ≤ P.syndromeEndpointGateBound (2 ^ j) ∧ a.layers.length ≤ P.syndromeEndpointDepthBound (2 ^ j) := by
  obtain ⟨a, hga, hda⟩ := P.exists_leftSolveAdder i hG j h
  obtain ⟨b, hgb, hdb⟩ := P.exists_leftChangeAdder hG j h
  rw [P.leftSyndromeLift_eq]
  exact P.exists_syndromeEndpointAdder_of_stages i _ _ _ a b hga hda hgb hdb

theorem exists_rightSyndromeEndpointAdder (L₀ : PairedLabels A G) (Q : SystematicNativePivot L₀.reverseTranslations H)
    (i : Bool) (hG : IsPGroup 2 G) (j : ℕ) (h : inversePeriodBound G (Fintype.card C) (2 ^ j)) :
    ∃ a : CleanAddition (Q.rightSyndromeLift i) (SyndromeEndpointWorkspace A C G),
      a.layers.flatten.length ≤ Q.syndromeEndpointGateBound (2 ^ j) ∧ a.layers.length ≤ Q.syndromeEndpointDepthBound (2 ^ j) := by
  obtain ⟨a, hga, hda⟩ := Q.exists_rightSolveAdder i hG j h
  obtain ⟨b, hgb, hdb⟩ := Q.exists_rightChangeAdder hG j h
  rw [rightSyndromeLift_eq L₀ Q]
  exact Q.exists_syndromeEndpointAdder_of_stages i _ _ _ a b hga hda hgb hdb

end SystematicNativePivot

end

end QLDPCEncoding
