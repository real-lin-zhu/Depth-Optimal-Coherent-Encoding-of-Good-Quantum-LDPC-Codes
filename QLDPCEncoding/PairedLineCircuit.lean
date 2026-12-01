import QLDPCEncoding.CNOTTranspose
import QLDPCEncoding.PairedLines

/-!
# Addressed inverse-addition gates on two physical lines

Only the active line and the selected banks on the other line appear in
the addressed gate list. Its action on the two lines is independent of
the initial values in those banks.
-/

namespace QLDPCEncoding

namespace CNOT

variable {W T : Type*}

def embedLayers (e : W ↪ T) (layers : List (List (CNOT W))) : List (List (CNOT T)) :=
  layers.map (List.map (embed e))

@[simp] theorem embedLayers_depth (e : W ↪ T) (layers : List (List (CNOT W))) :
    (embedLayers e layers).length = layers.length := by simp [embedLayers]

theorem flatten_embedLayers (e : W ↪ T) (layers : List (List (CNOT W))) :
    (embedLayers e layers).flatten = layers.flatten.map (embed e) := by
  induction layers with
  | nil => rfl
  | cons layer rest ih =>
    change layer.map (embed e) ++ (embedLayers e rest).flatten = (layer ++ rest.flatten).map (embed e)
    rw [ih, List.map_append]

@[simp] theorem embedLayers_gateCount (e : W ↪ T) (layers : List (List (CNOT W))) :
    (embedLayers e layers).flatten.length = layers.flatten.length := by
  rw [flatten_embedLayers, List.length_map]

theorem embed_disjoint (e : W ↪ T) {a b : CNOT W} (h : a.Disjoint b) :
    (embed e a).Disjoint (embed e b) :=
  ⟨fun h' => h.1 (e.injective h'), fun h' => h.2.1 (e.injective h'),
    fun h' => h.2.2.1 (e.injective h'), fun h' => h.2.2.2 (e.injective h')⟩

theorem embedLayers_valid (e : W ↪ T) {layers : List (List (CNOT W))}
    (h : ValidLayers layers) : ValidLayers (embedLayers e layers) := by
  intro layer hl
  obtain ⟨orig, ho, rfl⟩ := List.mem_map.mp hl
  exact (h orig ho).map _ fun _ _ hd => embed_disjoint e hd

end CNOT

namespace CNOTProgram

variable {I J : Type}

abbrev PairWire (I J : Type) := Bool × (I ⊕ J)

/-- Place the two data registers on one line and the two work banks on its partner. -/
def pairPlacement (e : Bool × J ↪ I ⊕ J) (active : Bool) : Wires I J ↪ PairWire I J where
  toFun
    | .inl i => (active, .inl i)
    | .inr (.inl j) => (active, .inr j)
    | .inr (.inr (.inl j)) => (!active, e (false, j))
    | .inr (.inr (.inr j)) => (!active, e (true, j))
  inj' := by
    intro w v h
    cases active <;> rcases w with i | j | a | b <;> rcases v with i' | j' | a' | b' <;>
      simp_all [e.injective.eq_iff]

/-- Execute first on one line, then on its partner after restoring the borrowed bank. -/
def pairSchedule (e : Bool × J ↪ I ⊕ J) (layers : List (List (CNOT (Wires I J)))) :
    List (List (CNOT (PairWire I J))) :=
  CNOT.embedLayers (pairPlacement e false) layers ++ CNOT.embedLayers (pairPlacement e true) layers

@[simp] theorem pairSchedule_depth (e : Bool × J ↪ I ⊕ J)
    (layers : List (List (CNOT (Wires I J)))) :
    (pairSchedule e layers).length = 2 * layers.length := by
  simp [pairSchedule, two_mul]

@[simp] theorem pairSchedule_gateCount (e : Bool × J ↪ I ⊕ J)
    (layers : List (List (CNOT (Wires I J)))) :
    (pairSchedule e layers).flatten.length = 2 * layers.flatten.length := by
  rw [pairSchedule, List.flatten_append, List.length_append,
    CNOT.embedLayers_gateCount, CNOT.embedLayers_gateCount, two_mul]

theorem pairSchedule_valid (e : Bool × J ↪ I ⊕ J) {layers : List (List (CNOT (Wires I J)))}
    (h : CNOT.ValidLayers layers) : CNOT.ValidLayers (pairSchedule e layers) := by
  intro layer hl
  rcases List.mem_append.mp hl with hl | hl
  · exact CNOT.embedLayers_valid (pairPlacement e false) h layer hl
  · exact CNOT.embedLayers_valid (pairPlacement e true) h layer hl

variable [DecidableEq I] [DecidableEq J]

private def dataWord (s : WorkState I J) : Bits (I ⊕ J) := Sum.elim s.1 s.2.1

private theorem run_onePairSide (e : Bool × J ↪ I ⊕ J) (active : Bool)
    (layers : List (List (CNOT (Wires I J)))) (update : Bits (I ⊕ J) → Bits (I ⊕ J))
    (h : ∀ z : Bits (Wires I J),
      let before := stateEquiv (I := I) (J := J) z
      let after := stateEquiv (CNOT.run layers.flatten z)
      after.2.2 = before.2.2 ∧ dataWord after = update (dataWord before))
    (s : Bits (PairWire I J)) :
    CNOT.run (CNOT.embedLayers (pairPlacement e active) layers).flatten s = fun p =>
      if p.1 = active then update (fun w => s (active, w)) p.2 else s p := by
  let place := pairPlacement e active
  let input := s ∘ place
  let output := CNOT.run layers.flatten input
  let embedded := CNOT.run (CNOT.embedLayers place layers).flatten s
  have hs : embedded ∘ place = output := by
    dsimp only [embedded, output, input]
    rw [CNOT.flatten_embedLayers, CNOT.run_embed]
  obtain ⟨hw, hd⟩ := h input
  have hinput : dataWord (stateEquiv input) = (fun w => s (active, w)) := by
    funext w
    cases w <;> rfl
  change dataWord (stateEquiv output) = update (dataWord (stateEquiv input)) at hd
  rw [hinput] at hd
  funext ⟨side, wire⟩
  by_cases ha : side = active
  · subst side
    simp only [if_pos rfl]
    cases wire with
    | inl a => exact (congrFun hs (.inl a)).trans (congrFun hd (.inl a))
    | inr b => exact (congrFun hs (.inr (.inl b))).trans (congrFun hd (.inr b))
  · simp only [ha, if_false]
    have hside : side = !active := by cases side <;> cases active <;> simp_all
    subst side
    by_cases he : wire ∈ Set.range e
    · obtain ⟨⟨tag, j⟩, rfl⟩ := he
      cases tag
      · exact (congrFun hs (.inr (.inr (.inl j)))).trans (congrFun (congrArg Prod.fst hw) j)
      · exact (congrFun hs (.inr (.inr (.inr j)))).trans (congrFun (congrArg Prod.snd hw) j)
    · rw [CNOT.flatten_embedLayers]
      apply CNOT.run_embed_off
      rintro ⟨w, hw⟩
      rcases w with i | j | a | b
      · exact ha (congrArg Prod.fst hw).symm
      · exact ha (congrArg Prod.fst hw).symm
      · exact he ⟨(false, a), congrArg Prod.snd hw⟩
      · exact he ⟨(true, b), congrArg Prod.snd hw⟩

private theorem run_pairSchedule (e : Bool × J ↪ I ⊕ J)
    (layers : List (List (CNOT (Wires I J)))) (update : Bits (I ⊕ J) → Bits (I ⊕ J))
    (h : ∀ z : Bits (Wires I J),
      let before := stateEquiv (I := I) (J := J) z
      let after := stateEquiv (CNOT.run layers.flatten z)
      after.2.2 = before.2.2 ∧ dataWord after = update (dataWord before))
    (s : Bits (PairWire I J)) :
    CNOT.run (pairSchedule e layers).flatten s = fun p => update (fun w => s (p.1, w)) p.2 := by
  rw [pairSchedule, List.flatten_append, CNOT.run_append,
    run_onePairSide e true layers update h, run_onePairSide e false layers update h]
  funext ⟨side, wire⟩
  cases side <;> simp

variable [Fintype I] [Fintype J]

/-- The emitted gates perform the forward shear on both lines. -/
theorem run_pair_emit (p : CNOTProgram I J) (e : Bool × J ↪ I ⊕ J)
    (W : Bits I →ₗ[Bit] Bits J) (M : Bits J ≃ₗ[Bit] Bits J)
    (h : ∀ x y w, run p (x, y, w) = (x, y + M.symm (W x), w)) (s : Bits (PairWire I J)) :
    CNOT.run (pairSchedule e p.emit).flatten s =
      fun wire => updatedLine W M (fun w => s (wire.1, w)) wire.2 := by
  apply run_pairSchedule
  intro z
  dsimp only
  let before := stateEquiv (I := I) (J := J) z
  have he : stateEquiv (CNOT.run p.emit.flatten z) = run p before := by
    rw [run_emit]
    exact stateEquiv.apply_symm_apply _
  have hr : run p before = (before.1, before.2.1 + M.symm (W before.1), before.2.2) :=
    h before.1 before.2.1 before.2.2
  rw [he, hr]
  constructor
  · rfl
  · funext q
    cases q <;> rfl

noncomputable def updatedLineTranspose (S : Bits I →ₗ[Bit] Bits J) (x : Bits (I ⊕ J)) : Bits (I ⊕ J) :=
  Sum.elim ((x ∘ Sum.inl) + transpose S (x ∘ Sum.inr)) (x ∘ Sum.inr)

/-- The transposed gate list uses the same wires and performs the transposed
shear on both physical lines. -/
theorem run_pair_transpose_emit (p : CNOTProgram I J) (e : Bool × J ↪ I ⊕ J)
    (S : Bits I →ₗ[Bit] Bits J) (h : ∀ x y w, run p (x, y, w) = (x, y + S x, w))
    (s : Bits (PairWire I J)) :
    CNOT.run (pairSchedule e (CNOT.transposeLayers p.emit)).flatten s =
      fun wire => updatedLineTranspose S (fun w => s (wire.1, w)) wire.2 := by
  apply run_pairSchedule
  intro z
  dsimp only
  rw [run_transpose_emit p S h z]
  constructor
  · rfl
  · funext q
    cases q <;> rfl

end CNOTProgram

end QLDPCEncoding
