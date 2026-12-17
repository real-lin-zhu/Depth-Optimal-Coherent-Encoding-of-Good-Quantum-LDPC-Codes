import QLDPCEncoding.BoundedArityLightCones
import QLDPCEncoding.LocalQubitOperators

/-!
# Operator support for disjoint bounded-arity qubit gates
-/

namespace QLDPCEncoding

open QEC.Semantics

noncomputable section

variable {I : Type} [Fintype I] [DecidableEq I]

local notation "Reg" => Qubit.QubitRegister I
local notation "Unitary" => Reg ≃ₗᵢ[ℂ] Reg

def qubitUnitaryConjugate (U : Unitary) (A : Operator Reg) : Operator Reg :=
  U.toLinearMap.comp (A.comp U.symm.toLinearMap)

theorem qubitUnitaryConjugate_trans (U V : Unitary) (A : Operator Reg) :
    qubitUnitaryConjugate (U.trans V) A = qubitUnitaryConjugate V (qubitUnitaryConjugate U A) := by
  apply LinearMap.ext
  intro x
  rfl

theorem qubitUnitaryConjugate_refl (A : Operator Reg) :
    qubitUnitaryConjugate (LinearIsometryEquiv.refl ℂ Reg) A = A := by
  apply LinearMap.ext
  intro x
  rfl

theorem qubitUnitaryConjugate_eq_of_commute (U : Unitary) {A : Operator Reg}
    (h : Commute U.toLinearMap A) : qubitUnitaryConjugate U A = A := by
  apply LinearMap.ext
  intro x
  have h' := DFunLike.congr_fun h.eq (U.symm x)
  change U (A (U.symm x)) = A (U (U.symm x)) at h'
  rw [U.apply_symm_apply] at h'
  exact h'

structure LocalQubitGate (I : Type) [Fintype I] [DecidableEq I] where
  wires : Finset I
  unitary : Qubit.QubitRegister I ≃ₗᵢ[ℂ] Qubit.QubitRegister I
  supported : (⟨wires⟩ : FiniteSubsystem I).OperatorSupportedOnRegister unitary.toLinearMap

structure BoundedArityQubitLayer (I : Type) [Fintype I] [DecidableEq I] (arity : ℕ) where
  gates : List (LocalQubitGate I)
  gate_arity : ∀ g ∈ gates, g.wires.card ≤ arity
  disjoint : gates.Pairwise (fun g h => Disjoint g.wires h.wires)

private theorem gates_eq_of_shared_wire {g h : LocalQubitGate I} (gates : List (LocalQubitGate I))
    (hd : gates.Pairwise (fun u v => Disjoint u.wires v.wires))
    (hg : g ∈ gates) (hh : h ∈ gates) {i : I} (hgi : i ∈ g.wires) (hhi : i ∈ h.wires) : g = h := by
  induction gates with
  | nil => simp at hg
  | cons a rest ih =>
    obtain ⟨ha, hrest⟩ := List.pairwise_cons.mp hd
    rcases List.mem_cons.mp hg with hga | hgTail
    · rcases List.mem_cons.mp hh with hha | hhTail
      · exact hga.trans hha.symm
      · exact (Finset.disjoint_left.mp (ha h hhTail) (hga ▸ hgi) hhi).elim
    · rcases List.mem_cons.mp hh with hha | hhTail
      · exact (Finset.disjoint_left.mp (ha g hgTail) (hha ▸ hhi) hgi).elim
      · exact ih hrest hgTail hhTail

namespace BoundedArityQubitLayer

variable {arity : ℕ} (layer : BoundedArityQubitLayer I arity)

private noncomputable def neighbors (i : I) : Finset I := by
  classical
  exact if h : ∃ g ∈ layer.gates, i ∈ g.wires then (Classical.choose h).wires else {i}

private theorem neighbors_of_gate {g : LocalQubitGate I} (hg : g ∈ layer.gates) {i : I} (hi : i ∈ g.wires) :
    layer.neighbors i = g.wires := by
  unfold neighbors
  let h : ∃ u ∈ layer.gates, i ∈ u.wires := ⟨g, hg, hi⟩
  rw [dif_pos h]
  exact congrArg LocalQubitGate.wires (gates_eq_of_shared_wire layer.gates layer.disjoint
    (Classical.choose_spec h).1 hg (Classical.choose_spec h).2 hi)

/-- Unused wires have singleton neighborhoods. Wires of a gate have
that gate's support as their entire neighborhood. -/
def footprint (ha : 1 ≤ arity) : GateNeighborhood I arity where
  neighbors := layer.neighbors
  self_mem i := by
    classical
    unfold neighbors
    split
    · rename_i h
      exact (Classical.choose_spec h).2
    · exact Finset.mem_singleton_self i
  symmetric := by
    classical
    intro i j hij
    by_cases h : ∃ g ∈ layer.gates, i ∈ g.wires
    · obtain ⟨g, hg, hi⟩ := h
      have hj : j ∈ g.wires := (layer.neighbors_of_gate hg hi) ▸ hij
      rw [layer.neighbors_of_gate hg hj]
      exact hi
    · have hji : j = i := by simpa only [neighbors, dif_neg h, Finset.mem_singleton] using hij
      subst j
      exact hij
  card_le i := by
    classical
    unfold neighbors
    split
    · rename_i h
      exact layer.gate_arity _ (Classical.choose_spec h).1
    · rw [Finset.card_singleton]
      exact ha

theorem footprint_neighbors (ha : 1 ≤ arity) {g : LocalQubitGate I} (hg : g ∈ layer.gates)
    {i : I} (hi : i ∈ g.wires) : (layer.footprint ha).neighbors i = g.wires :=
  layer.neighbors_of_gate hg hi

end BoundedArityQubitLayer

def localQubitGateProgram : List (LocalQubitGate I) → Unitary
  | [] => LinearIsometryEquiv.refl ℂ Reg
  | g :: rest => g.unitary.trans (localQubitGateProgram rest)

def boundedArityCircuitUnitary {arity : ℕ} : List (BoundedArityQubitLayer I arity) → Unitary
  | [] => LinearIsometryEquiv.refl ℂ Reg
  | layer :: rest => (localQubitGateProgram layer.gates).trans (boundedArityCircuitUnitary rest)

private theorem gateProgram_supported_on_grown {arity : ℕ} (p : GateNeighborhood I arity) (s : Finset I)
    (gates : List (LocalQubitGate I)) (hg : ∀ g ∈ gates, ∀ i ∈ g.wires, p.neighbors i = g.wires)
    (A : Operator Reg) (hA : (⟨p.grow s⟩ : FiniteSubsystem I).OperatorSupportedOnRegister A) :
    (⟨p.grow s⟩ : FiniteSubsystem I).OperatorSupportedOnRegister
      (qubitUnitaryConjugate (localQubitGateProgram gates) A) := by
  let T : FiniteSubsystem I := ⟨p.grow s⟩
  induction gates generalizing A with
  | nil => simpa only [localQubitGateProgram, qubitUnitaryConjugate_refl] using hA
  | cons g rest ih =>
    rw [localQubitGateProgram, qubitUnitaryConjugate_trans]
    apply ih (fun k hk => hg k (List.mem_cons_of_mem g hk))
    let S : FiniteSubsystem I := ⟨g.wires⟩
    have hLocal := hg g List.mem_cons_self
    by_cases hsub : g.wires ⊆ p.grow s
    · have hU := qubitSupported_mono S T hsub g.supported
      have hAdj := qubitSupported_adjoint T hU
      rw [LinearIsometryEquiv.adjoint_toLinearMap_eq_symm] at hAdj
      exact T.supported_mul hU (T.supported_mul hA hAdj)
    · have hdis : Disjoint S.selected T.selected := by
        apply Finset.disjoint_left.mpr
        intro i hi hT
        apply hsub
        obtain ⟨j, hj, hji⟩ := Finset.mem_biUnion.mp hT
        have hjg : j ∈ g.wires := (hLocal i hi) ▸ p.symmetric hji
        intro k hk
        exact Finset.mem_biUnion.mpr ⟨j, hj, (hLocal j hjg).symm ▸ hk⟩
      rw [qubitUnitaryConjugate_eq_of_commute g.unitary (qubitSupported_commute_of_disjoint S T hdis g.supported hA)]
      exact hA

theorem qubitSupported_boundedArityLayer {arity : ℕ} (layer : BoundedArityQubitLayer I arity) (ha : 1 ≤ arity)
    (s : Finset I) (A : Operator Reg) (hA : (⟨s⟩ : FiniteSubsystem I).OperatorSupportedOnRegister A) :
    (⟨(layer.footprint ha).grow s⟩ : FiniteSubsystem I).OperatorSupportedOnRegister
      (qubitUnitaryConjugate (localQubitGateProgram layer.gates) A) :=
  gateProgram_supported_on_grown (layer.footprint ha) s layer.gates
    (fun _ hg _ hi => layer.footprint_neighbors ha hg hi) A
    (qubitSupported_mono ⟨s⟩ _ ((layer.footprint ha).subset_grow s) hA)

/-- The actual conjugated operator is supported on the corresponding
forward cone for any fixed arity bound. -/
theorem qubitSupported_boundedArityCircuit {arity : ℕ} (layers : List (BoundedArityQubitLayer I arity)) (ha : 1 ≤ arity)
    (s : Finset I) (A : Operator Reg) (hA : (⟨s⟩ : FiniteSubsystem I).OperatorSupportedOnRegister A) :
    (⟨GateNeighborhood.cone (layers.map (fun layer => layer.footprint ha)) s⟩ : FiniteSubsystem I).OperatorSupportedOnRegister
      (qubitUnitaryConjugate (boundedArityCircuitUnitary layers) A) := by
  induction layers generalizing s A with
  | nil => simpa only [GateNeighborhood.cone, List.map_nil, List.foldl_nil, boundedArityCircuitUnitary,
      qubitUnitaryConjugate_refl] using hA
  | cons layer rest ih =>
    rw [boundedArityCircuitUnitary, qubitUnitaryConjugate_trans]
    exact ih _ _ (qubitSupported_boundedArityLayer layer ha s A hA)

end

end QLDPCEncoding
