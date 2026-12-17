import QLDPCEncoding.Quantum
import QLDPCEncoding.SparseLayers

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

end QLDPCEncoding
