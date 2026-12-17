import QLDPCEncoding.StageMoves

namespace QLDPCEncoding.TailProjection.StageMoves
open AdditiveFFT EvalTree TailEvaluation
variable {P U I : Type} [Fintype P] [Fintype U] [DecidableEq P] [DecidableEq U]
    [Fintype I] [DecidableEq I] {m k L B q : ℕ}

/-- Readout uses a layout change, a forward sweep, the copy layer and
a reversed sweep. Each sweep reads and writes the operand references. -/
def publishCost {X Y W : Type} (a : Pass X Y W) (o : VisitOrder Y) :=
  8*slots a.layers + 2*(1+2*o.items.length) + 4*(2*slots a.layers+1+2*o.items.length)

theorem publishCost_le {X Y W : Type} (a : Pass X Y W) (o : VisitOrder Y) :
    publishCost a o ≤ 8*slots (a.publish o) := by
  simp only [publishCost,slots,Pass.publish,List.length_append,List.flatten_append,
    CNOT.embedLayers_depth,CNOT.embedLayers_gateCount,CNOT.flatten_reverseLayers,
    List.length_reverse,localCopy,List.length_map,List.flatten_singleton,List.length_cons,List.length_nil]
  simp only [CNOT.reverseLayers,List.length_map,List.length_reverse]
  omega

variable (po : Fin (Fintype.card P) ≃ P) (vo : Fin (Fintype.card U) ≃ U)

def sliceCost (m L B k q : ℕ) : Option (Counted (AdderImage (Active (P ⊕ U) k) (Finset (P ⊕ U)))) :=
  let t := fun _ : Finset P => (⟨⟨U⟩,k,vo⟩ : Task)
  let o := (WireOrder.masks po).toVisitOrder
  (compileIndexed m L B k q L t o (VisitIndex.masks po)).map fun c =>
    let p := Shared.readout c.layers c.output
    let y := outputOrder o t
    let a := sliceLayers k po vo
    let u := compose ⟨a,4*slots a⟩ ⟨p.publish y,publishCost p y⟩
    let pool : Bank := ⟨⟨Fin (3*q)⟩,WireOrder.numbered (Equiv.refl _)⟩
    let bank := c.memory.append pool
    let e := (Equiv.refl (Active (P ⊕ U) k)).sumCongr
      ((joinOutputs (P := P) (U := U)).sumCongr (Equiv.refl (SliceWork P U k bank.index.carrier)))
    ⟨⟨sliceBank po vo k bank,CNOT.embedLayers e.toEmbedding u.value⟩,u.work + 2*slots u.value⟩

set_option maxHeartbeats 800000 in
theorem sliceCost_spec {y : AdderImage (Active (P ⊕ U) k) (Finset (P ⊕ U))}
    (h : slicedIndexed po vo m L B k q = some y) :
    ∃ cost, sliceCost po vo m L B k q = some ⟨y,cost⟩ ∧ cost ≤ 14*slots y.2 := by
  unfold slicedIndexed familyIndexed at h
  obtain ⟨_,hh,rfl⟩ := Option.map_eq_some_iff.mp h
  obtain ⟨c,hc,rfl⟩ := Option.map_eq_some_iff.mp hh
  unfold sliceCost
  dsimp only
  rw [hc]
  refine ⟨_,rfl,?_⟩
  let p := Shared.readout c.layers c.output
  let t := fun _ : Finset P => (⟨⟨U⟩,k,vo⟩ : Task)
  let o := (WireOrder.masks po).toVisitOrder
  let z := outputOrder o t
  let a := sliceLayers k po vo
  let u := compose ⟨a,4*slots a⟩ ⟨p.publish z,publishCost p z⟩
  have hu : u.work ≤ (8+4)*slots u.value :=
    compose_work _ _ (Nat.mul_le_mul_right _ (by decide : 4 ≤ 8)) (publishCost_le p z)
  have he : slots (joinSliceLayers k po vo (p.publish z)) = slots u.value := by
    simp only [joinSliceLayers,slots,CNOT.embedLayers_depth,CNOT.embedLayers_gateCount]
    rfl
  change u.work + 2*slots u.value ≤ 14*slots (joinSliceLayers k po vo (p.publish z))
  rw [he]
  omega

variable (order : Fin m ≃ I) (E : Finset (Finset I))

/-- The two placements of the support copy, slice relabeling and
composition, including the cost of the published slice circuit. -/
def fastCost (he : ∀ a ∈ E, a.card ≤ k) (L B q : ℕ) :
    Option (Counted (AdderImage E (Finset I))) :=
  if hp : 3*L ≤ m then
    let po := cardOrder (Equiv.refl (Fin (3*L)))
    let vo := cardOrder (Equiv.refl (Fin (m-3*L)))
    (sliceCost po vo m L B k q).map fun z =>
      let a := supportRows order E he
      let e := splitOrder order L hp
      let f := (renameActive e k).sumCongr
        ((renameSet e).sumCongr (Equiv.refl z.value.1.index.carrier))
      let b := CNOT.embedLayers f.toEmbedding z.value.2
      ⟨⟨supportBank order k z.value.1,CleanAddition.composeLayers a b⟩,
        z.work + 2*slots z.value.2 + 6*slots a + 4*(2*slots a + slots z.value.2)⟩
  else none

theorem fastCost_spec (he : ∀ a ∈ E, a.card ≤ k) {y : AdderImage E (Finset I)}
    (h : fastAt order E (supportOrder order E) he L B q = some y) :
    ∃ cost, fastCost order E he L B q = some ⟨y,cost⟩ ∧ cost ≤ 20*slots y.2 := by
  unfold fastAt at h
  split at h
  next hp =>
    obtain ⟨z,hz,rfl⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨c,hc,hb⟩ := sliceCost_spec _ _ hz
    unfold fastCost
    dsimp only
    rw [dif_pos hp,hc]
    refine ⟨_,rfl,?_⟩
    let f := (renameActive (splitOrder order L hp) k).sumCongr
      ((renameSet (splitOrder order L hp)).sumCongr (Equiv.refl z.1.index.carrier))
    have ht := compose_slots ⟨supportRows order E he,0⟩ ⟨CNOT.embedLayers f.toEmbedding z.2,0⟩
    rw [show slots (CNOT.embedLayers f.toEmbedding z.2) = slots z.2 by
      simp only [slots,CNOT.embedLayers_depth,CNOT.embedLayers_gateCount]] at ht
    change _ ≤ 20*slots (compose ⟨supportRows order E he,0⟩ ⟨CNOT.embedLayers f.toEmbedding z.2,0⟩).value
    rw [ht]
    dsimp only
    omega
  · contradiction

def coordinateCost (plan : TailPlan E k) : Option (Counted (AdderImage E (Finset I))) :=
  match plan with
  | .low _ he => if 64 ≤ Nat.clog 2 (m+2) then
      fastCost order E he (Nat.clog 2 (m+2)) (intervalRounds m k) (2^m)
    else (coordinatesAt E order (supportOrder order E) plan).map fun y => ⟨y,0⟩
  | .high _ _ => (coordinatesAt E order (supportOrder order E) plan).map fun y => ⟨y,0⟩

theorem coordinateCost_spec (plan : TailPlan E k) {y : AdderImage E (Finset I)}
    (h : coordinateLayers E order plan = some y) :
    ∃ cost, coordinateCost order E plan = some ⟨y,cost⟩ ∧ cost ≤ 20*slots y.2 := by
  rw [← coordinatesAt_eq] at h
  cases plan with
  | high => cases h; exact ⟨0,rfl,Nat.zero_le _⟩
  | low _ he =>
    simp only [coordinatesAt,coordinateCost] at h ⊢
    split at h <;> rename_i hl
    · rw [if_pos hl]
      exact fastCost_spec order E he h
    · cases h; simp [hl]

end QLDPCEncoding.TailProjection.StageMoves
