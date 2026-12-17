import QLDPCEncoding.NativeSyndromeLifts
import QLDPCEncoding.FastLineChange

/-!
# A clean CNOT addition for one endpoint lift

Solve the selected pivot, copy it onto its physical labels, and apply
the systematic line change. Both intermediate words are cleared.
-/

namespace QLDPCEncoding

open FastLine

noncomputable section

set_option synthInstance.maxSize 8192
set_option maxHeartbeats 1000000

variable {A C G : Type} [Group G] [Fintype A] [Fintype C] [Fintype G]
  [DecidableEq A] [DecidableEq C] [DecidableEq G]
variable {L : PairedLabels A G} {H : Matrix C A Bit}

abbrev SyndromeEndpointWorkspace (A C G : Type) :=
  (A × G) ⊕ (((C × G) ⊕ (SyndromeLineBanks A C G ⊕ Empty)) ⊕ SyndromeLineBanks A C G)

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


private theorem solveAdder {T : Endomorphism (C × G)} {c : Cost}
    (ha : Implements T c) (hw : c.work ≤ Fintype.card (Face A A G)) (i : Bool) :
    ∃ D : CleanAddition (if i then T else LinearMap.id) (SyndromeLineBanks A C G),
      D.layers.flatten.length ≤ c.gates + Fintype.card (C × G) ∧
      D.layers.length ≤ c.depth + 1 := by
  have hw' : c.work ≤ Fintype.card (SyndromeLineBanks A C G) := by
    simp only [SyndromeLineBanks,AdditionWires,Fintype.card_sum]
    simp only [Face,Fintype.card_prod] at hw ⊢
    omega
  cases i with
  | false =>
    obtain ⟨D,hg,hd⟩ := (FastLine.copy (I := C × G)).pad
      (W := SyndromeLineBanks A C G) (Nat.zero_le _)
    exact ⟨D,hg.trans (Nat.le_add_left _ _),hd.trans (Nat.le_add_left _ _)⟩
  | true =>
    obtain ⟨D,hg,hd⟩ := ha.pad hw'
    exact ⟨D,hg.trans (Nat.le_add_right _ _),hd.trans (Nat.le_add_right _ _)⟩

def syndromeEndpointGateBound (T : Cost) : ℕ :=
  4*(T.gates+Fintype.card (C × G))+2*Fintype.card (C × G)+P.changeGateBound T

def syndromeEndpointDepthBound (T : Cost) : ℕ :=
  4*(T.depth+1)+2+P.changeDepthBound T

private theorem exists_syndromeEndpointAdder_of_stages (i : Bool) (T : Cost)
    (S : Module.End Bit (Line C G)) (Q : Module.End Bit (Line A G))
    (a : CleanAddition S (SyndromeLineBanks A C G)) (b : CleanAddition Q (SyndromeLineBanks A C G))
    (hga : a.layers.flatten.length ≤ T.gates + Fintype.card (C × G))
    (hda : a.layers.length ≤ T.depth + 1)
    (hgb : b.layers.flatten.length ≤ P.changeGateBound T) (hdb : b.layers.length ≤ P.changeDepthBound T) :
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

theorem exists_leftSyndromeEndpointAdder (i : Bool) {c : Cost}
    (ha : Implements (regularLine (P.pivot⁻¹).val) c) (hw : c.work ≤ Fintype.card (Face A A G)) :
    ∃ a : CleanAddition (P.leftSyndromeLift i) (SyndromeEndpointWorkspace A C G),
      a.layers.flatten.length ≤ P.syndromeEndpointGateBound c ∧ a.layers.length ≤ P.syndromeEndpointDepthBound c := by
  obtain ⟨a, hga, hda⟩ := solveAdder ha hw i
  obtain ⟨b, hgb, hdb⟩ := P.leftChangeAdder ha hw
  rw [P.leftSyndromeLift_eq]
  exact P.exists_syndromeEndpointAdder_of_stages i _ _ _ a b hga hda hgb hdb

theorem exists_rightSyndromeEndpointAdder (L₀ : PairedLabels A G) (Q : SystematicNativePivot L₀.reverseTranslations H)
    (i : Bool) {c : Cost}
    (ha : Implements (regularLine (Q.pivot⁻¹).val) c) (hw : c.work ≤ Fintype.card (Face A A G)) :
    ∃ a : CleanAddition (Q.rightSyndromeLift i) (SyndromeEndpointWorkspace A C G),
      a.layers.flatten.length ≤ Q.syndromeEndpointGateBound c ∧ a.layers.length ≤ Q.syndromeEndpointDepthBound c := by
  obtain ⟨a, hga, hda⟩ := solveAdder (Implements.rightAction _ ha) hw i
  obtain ⟨b, hgb, hdb⟩ := Q.rightChangeAdder ha hw
  rw [rightSyndromeLift_eq L₀ Q]
  exact Q.exists_syndromeEndpointAdder_of_stages i _ _ _ a b hga hda hgb hdb

end SystematicNativePivot

end

end QLDPCEncoding
