import QLDPCEncoding.CoherentInverse

/-!
# Elementary CNOT gates for the layered inverse circuit

Every matching emits a list of addressed two-qubit gates on disjoint wires.
Their sequential bit action implements the matching's linear addition.
-/

namespace QLDPCEncoding

structure CNOT (W : Type*) where
  control : W
  target : W
  distinct : control ≠ target

namespace CNOT

def embed {W T : Type*} (e : W ↪ T) (gate : CNOT W) : CNOT T :=
  ⟨e gate.control, e gate.target, fun h => gate.distinct (e.injective h)⟩

variable {W : Type*} [DecidableEq W]

def apply (gate : CNOT W) (x : Bits W) : Bits W :=
  fun i => x i + if gate.target = i then x gate.control else 0

def run (gates : List (CNOT W)) (x : Bits W) : Bits W :=
  gates.foldl (fun y gate => gate.apply y) x

@[simp] theorem run_append (gates next : List (CNOT W)) (x : Bits W) :
    run (gates ++ next) x = run next (run gates x) := List.foldl_append

theorem run_embed {T : Type*} [DecidableEq T]
    (e : W ↪ T) (gates : List (CNOT W)) (s : Bits T) :
    run (gates.map (embed e)) s ∘ e = run gates (s ∘ e) := by
  induction gates generalizing s with
  | nil => rfl
  | cons g gs ih =>
    change run (gs.map (embed e)) ((embed e g).apply s) ∘ e = run gs (g.apply (s ∘ e))
    rw [ih]
    congr 1
    funext i
    simp [apply, embed, e.injective.eq_iff]

omit [DecidableEq W] in
theorem run_embed_off {T : Type*} [DecidableEq T]
    (e : W ↪ T) (gates : List (CNOT W)) (s : Bits T) (t : T) (h : t ∉ Set.range e) :
    run (gates.map (embed e)) s t = s t := by
  induction gates generalizing s with
  | nil => rfl
  | cons g gs ih =>
    change run (gs.map (embed e)) ((embed e g).apply s) t = s t
    rw [ih]
    have hn : e g.target ≠ t := fun he => h ⟨g.target, he⟩
    simp [apply, embed, hn]

/-- Distinct gates in the layer have four distinct physical endpoints. -/
def Disjoint (a b : CNOT W) : Prop :=
  a.control ≠ b.control ∧ a.target ≠ b.target ∧
    a.control ≠ b.target ∧ a.target ≠ b.control

end CNOT

variable {I J W : Type*}

/-- Separate placements of the control and target registers. -/
structure GatePlacement (I J W : Type*) where
  control : I ↪ W
  target : J ↪ W
  separate : ∀ i j, control i ≠ target j

namespace GatePlacement

def gate (place : GatePlacement I J W) (edge : J × I) : CNOT W :=
  ⟨place.control edge.2, place.target edge.1, place.separate edge.2 edge.1⟩

noncomputable def emit (place : GatePlacement I J W) (m : Matching I J) : List (CNOT W) :=
  m.edges.toList.map place.gate

@[simp] theorem length_emit (place : GatePlacement I J W) (m : Matching I J) :
    (place.emit m).length = m.edges.card := by
  simp [emit, Finset.length_toList]

theorem emitted_gates_disjoint (place : GatePlacement I J W) (m : Matching I J)
    {a b : CNOT W} (ha : a ∈ place.emit m) (hb : b ∈ place.emit m) (h : a ≠ b) :
    a.Disjoint b := by
  rcases List.mem_map.mp ha with ⟨ea, hea, rfl⟩
  rcases List.mem_map.mp hb with ⟨eb, heb, rfl⟩
  have hne : ea ≠ eb := fun he => h (congrArg place.gate he)
  exact ⟨fun h => hne (m.controls (Finset.mem_toList.mp hea) (Finset.mem_toList.mp heb)
      (place.control.injective h)),
    fun h => hne (m.targets (Finset.mem_toList.mp hea) (Finset.mem_toList.mp heb)
      (place.target.injective h)),
    place.separate _ _, (place.separate _ _).symm⟩

theorem emit_nodup (place : GatePlacement I J W) (m : Matching I J) :
    (place.emit m).Nodup := by
  apply m.edges.nodup_toList.map
  intro a b h
  exact Prod.ext (place.target.injective (congrArg CNOT.target h))
    (place.control.injective (congrArg CNOT.control h))

variable [DecidableEq W]

private theorem run_edges (place : GatePlacement I J W) (edges : List (J × I))
    (x : Bits W) (q : W) :
    CNOT.run (edges.map place.gate) x q = x q +
      (edges.map (fun e => if place.target e.1 = q then x (place.control e.2) else 0)).sum := by
  induction edges generalizing x with
  | nil => simp [CNOT.run]
  | cons e es ih =>
    change CNOT.run (es.map place.gate) ((place.gate e).apply x) q = _
    rw [ih]
    have hs (i : I) : (place.gate e).apply x (place.control i) = x (place.control i) := by
      simp [CNOT.apply, gate, (place.separate i e.1).symm]
    simp_rw [hs]
    simp only [CNOT.apply, gate, List.map_cons, List.sum_cons, add_assoc]
    rfl

theorem run_emit_at (place : GatePlacement I J W) (m : Matching I J) (x : Bits W) (q : W) :
    CNOT.run (place.emit m) x q = x q +
      ∑ e ∈ m.edges, if place.target e.1 = q then x (place.control e.2) else 0 := by
  classical
  rw [emit, run_edges]
  congr 1
  simpa only [Finset.toList_toFinset] using
    (List.sum_toFinset (fun e => if place.target e.1 = q then x (place.control e.2) else 0)
      m.edges.nodup_toList).symm

@[simp] theorem run_emit_target [DecidableEq J] (place : GatePlacement I J W)
    (m : Matching I J) (x : Bits W) (j : J) :
    CNOT.run (place.emit m) x (place.target j) =
      x (place.target j) + m.linear (x ∘ place.control) j := by
  simp [run_emit_at, place.target.injective.eq_iff]

theorem run_emit_off_target (place : GatePlacement I J W)
    (m : Matching I J) (x : Bits W) (q : W) (h : ∀ j, place.target j ≠ q) :
    CNOT.run (place.emit m) x q = x q := by
  simp [run_emit_at, h]

end GatePlacement

namespace Layer

open CNOTProgram

variable {I J : Type} [Fintype J] [DecidableEq I] [DecidableEq J]

private def inputWire : I ↪ Wires I J :=
  ⟨Sum.inl, Sum.inl_injective⟩

private def targetWire : J ↪ Wires I J :=
  ⟨fun j => .inr (.inl j), fun _ _ h => Sum.inl.inj (Sum.inr.inj h)⟩

private def firstBank : J ↪ Wires I J :=
  ⟨fun j => .inr (.inr (.inl j)), fun _ _ h => Sum.inl.inj (Sum.inr.inj (Sum.inr.inj h))⟩

private def secondBank : J ↪ Wires I J :=
  ⟨fun j => .inr (.inr (.inr j)), fun _ _ h => Sum.inr.inj (Sum.inr.inj (Sum.inr.inj h))⟩

@[simp] private theorem inputWire_apply (i : I) :
    inputWire (J := J) i = .inl i := rfl

@[simp] private theorem targetWire_apply (j : J) :
    targetWire (I := I) j = .inr (.inl j) := rfl

@[simp] private theorem firstBank_apply (j : J) :
    firstBank (I := I) j = .inr (.inr (.inl j)) := rfl

@[simp] private theorem secondBank_apply (j : J) :
    secondBank (I := I) j = .inr (.inr (.inr j)) := rfl

private def loadPlacement : GatePlacement I J (Wires I J) :=
  ⟨inputWire, firstBank, fun _ _ => by simp⟩

private def bankPlacement : Bool → GatePlacement J J (Wires I J)
  | false => ⟨secondBank, firstBank, fun _ _ => by simp⟩
  | true => ⟨firstBank, secondBank, fun _ _ => by simp⟩

private def readPlacement : Bool → GatePlacement J J (Wires I J)
  | false => ⟨secondBank, targetWire, fun _ _ => by simp⟩
  | true => ⟨firstBank, targetWire, fun _ _ => by simp⟩

/-- The individual physical CNOTs in a layer. -/
noncomputable def emit : Layer I J → List (CNOT (Wires I J))
  | .load m => loadPlacement.emit m
  | .bank b m => (bankPlacement b).emit m
  | .read b => (readPlacement b).emit (Matching.ofEquiv (Equiv.refl J))

omit [DecidableEq I] [DecidableEq J] in
@[simp] theorem length_emit (l : Layer I J) : l.emit.length = l.gateCount := by
  cases l <;> simp [emit, gateCount]

omit [DecidableEq I] [DecidableEq J] in
theorem emit_gates_disjoint (l : Layer I J) {a b : CNOT (Wires I J)}
    (ha : a ∈ l.emit) (hb : b ∈ l.emit) (h : a ≠ b) : a.Disjoint b := by
  cases l <;> exact GatePlacement.emitted_gates_disjoint _ _ ha hb h

theorem run_emit (l : Layer I J) (x : Bits (Wires I J)) :
    CNOT.run l.emit x = stateEquiv.symm (l.apply (stateEquiv x)) := by
  funext w
  rcases w with i | y | a | b <;> cases l with
  | load m =>
    simp [emit, stateEquiv, apply, GatePlacement.run_emit_at, loadPlacement]
  | bank swapped m =>
    cases swapped <;>
      simp [emit, stateEquiv, apply, GatePlacement.run_emit_at, bankPlacement]
  | read swapped =>
    cases swapped <;>
      simp [emit, stateEquiv, apply, GatePlacement.run_emit_at, readPlacement,
        Matching.ofEquiv, Finset.sum_map]

end Layer

namespace CNOTProgram

variable {I J : Type} [Fintype J] [DecidableEq I] [DecidableEq J]

/-- Preserve the compiler's layer boundaries in the addressed gate list. -/
noncomputable def emit (p : CNOTProgram I J) : List (List (CNOT (Wires I J))) :=
  p.map Layer.emit

omit [DecidableEq I] [DecidableEq J] in
theorem emit_gateCount (p : CNOTProgram I J) : p.emit.flatten.length = p.gateCount := by
  induction p with
  | nil => rfl
  | cons l p ih => simp [emit, ← ih]

omit [DecidableEq I] [DecidableEq J] in
theorem emit_depth (p : CNOTProgram I J) : p.emit.length = p.length := by
  simp [emit]

theorem run_emit (p : CNOTProgram I J) (x : Bits (Wires I J)) :
    CNOT.run p.emit.flatten x = wirePermutation p x := by
  change CNOT.run p.emit.flatten x = stateEquiv.symm (run p (stateEquiv x))
  induction p generalizing x with
  | nil => simp [emit, CNOT.run]
  | cons l p ih =>
    change CNOT.run (l.emit ++ (emit p).flatten) x = _
    rw [CNOT.run_append, ih, Layer.run_emit, Equiv.apply_symm_apply, run_cons]

end CNOTProgram

end QLDPCEncoding
