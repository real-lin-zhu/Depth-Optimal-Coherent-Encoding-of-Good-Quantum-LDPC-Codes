import QLDPCEncoding.ControlledAddition
import QEC.Locality.CorrectableRegions.CorrectableRegionClosure

/-!
# Addressed gates for extracting a native CSS check

The wire footprints record each flag and each data site acted on by an
elementary gate. Disjoint footprints imply commutation of the actual
operators used in the extraction circuit.
-/

namespace QLDPCEncoding

open QEC.Coding QEC.Coding.PauliSymplectic QEC.Locality QEC.Semantics
open scoped TensorProduct

noncomputable section

inductive CheckExtractionGate (κ ι : Type) where
  | hadamard (flag : κ)
  | control (xType : Bool) (flag : κ) (data : ι)

namespace CheckExtractionGate

variable {κ ι : Type} [Fintype κ] [Fintype ι] [DecidableEq κ] [DecidableEq ι]

def wires : CheckExtractionGate κ ι → Finset (κ ⊕ ι)
  | .hadamard a => {Sum.inl a}
  | .control _ a p => {Sum.inl a, Sum.inr p}

def operator : CheckExtractionGate κ ι → Module.End ℂ (Qubit.QubitRegister κ ⊗[ℂ] Qubit.QubitRegister ι)
  | .hadamard a => TensorProduct.map (flagHadamard a) LinearMap.id
  | .control t a p => flagControlled a (purePauliOperator t (Pi.single p 1))

private theorem hadamards_commute {a b : κ} (h : a ≠ b) :
    Commute (operator (hadamard a : CheckExtractionGate κ ι)) (operator (hadamard b : CheckExtractionGate κ ι)) := by
  change (TensorProduct.map (flagHadamard a) (LinearMap.id : Module.End ℂ (Qubit.QubitRegister ι))).comp
      (TensorProduct.map (flagHadamard b) LinearMap.id) =
    (TensorProduct.map (flagHadamard b) LinearMap.id).comp (TensorProduct.map (flagHadamard a) LinearMap.id)
  rw [← TensorProduct.map_comp, ← TensorProduct.map_comp]
  exact congrArg (fun T => TensorProduct.map T (LinearMap.id.comp (LinearMap.id : Module.End ℂ (Qubit.QubitRegister ι))))
    (flagHadamard_commute h).eq

private theorem css_single_support (t : Bool) (p : ι) :
    support (if t then cssXCheck (Pi.single p 1) else cssZCheck (Pi.single p 1)) = {p} := by
  ext q
  cases t <;> by_cases h : q = p <;>
    simp [hammingSupport, Pi.single_apply, h]

private theorem controls_commute (t u : Bool) (a b : κ) {p q : ι} (h : p ≠ q) :
    Commute (operator (control t a p)) (operator (control u b q)) := by
  apply flagControlled_commute
  apply toQubitOperator_commute_of_commutes
  apply commutes_of_disjoint_support
  rw [css_single_support, css_single_support]
  exact Finset.disjoint_singleton.mpr h

theorem commute_of_disjoint (a b : CheckExtractionGate κ ι) (h : Disjoint a.wires b.wires) :
    Commute a.operator b.operator := by
  cases a with
  | hadamard a =>
    cases b with
    | hadamard b =>
      apply hadamards_commute
      intro he
      subst b
      exact Finset.disjoint_left.mp h (show (Sum.inl a : κ ⊕ ι) ∈ {Sum.inl a} from by simp) (by simp [wires])
    | control t b q =>
      apply flagHadamard_controlled_commute
      intro he
      subst b
      exact Finset.disjoint_left.mp h (show (Sum.inl a : κ ⊕ ι) ∈ {Sum.inl a} from by simp) (by simp [wires])
  | control t a p =>
    cases b with
    | hadamard b =>
      apply Commute.symm
      apply flagHadamard_controlled_commute
      intro he
      subst b
      exact Finset.disjoint_left.mp h (show (Sum.inl a : κ ⊕ ι) ∈ {Sum.inl a, Sum.inr p} from by simp) (by simp [wires])
    | control u b q =>
      apply controls_commute
      intro he
      subst q
      exact Finset.disjoint_left.mp h (show (Sum.inr p : κ ⊕ ι) ∈ {Sum.inl a, Sum.inr p} from by simp) (by simp [wires])

/-- One check's gates as singleton layers, with Hadamards at both ends. -/
def checkGateLayers (a : κ) (t : Bool) (w : Bits ι) : List (List (CheckExtractionGate κ ι)) :=
  [[.hadamard a]] ++ ((hammingSupport w).toList.map fun p => [.control t a p]) ++ [[.hadamard a]]

private theorem flatten_singletons {M N : Type} (xs : List M) (f : M → N) :
    (xs.map fun x => [f x]).flatten = xs.map f := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [ih]

theorem checkGateLayers_valid (a : κ) (t : Bool) (w : Bits ι) :
    ∀ layer ∈ checkGateLayers a t w, layer.Pairwise fun x y => Disjoint x.wires y.wires := by
  intro layer hl
  simp only [checkGateLayers, List.mem_append, List.mem_singleton] at hl
  rcases hl with (rfl | hl) | rfl
  · simp
  · obtain ⟨p, _, rfl⟩ := List.mem_map.mp hl
    simp
  · simp

theorem checkGateLayers_wires (a : κ) (t : Bool) (w : Bits ι)
    (gate : CheckExtractionGate κ ι) (hg : gate ∈ (checkGateLayers a t w).flatten) :
    gate.wires ⊆ insert (Sum.inl a) ((hammingSupport w).map ⟨Sum.inr, Sum.inr_injective⟩) := by
  simp only [checkGateLayers, List.flatten_append, List.flatten_cons, List.flatten_nil, List.append_nil,
    flatten_singletons, List.mem_append, List.mem_singleton] at hg
  rcases hg with (rfl | hg) | rfl
  · simp [wires]
  · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hg
    simp [wires, Finset.mem_toList.mp hp]
  · simp [wires]

theorem checkGateLayers_resources (a : κ) (t : Bool) (w : Bits ι) :
    (checkGateLayers a t w).flatten.length = (hammingSupport w).card + 2 ∧
      (checkGateLayers a t w).length = (hammingSupport w).card + 2 := by
  simp only [checkGateLayers, List.flatten_append, List.flatten_cons, List.flatten_nil, List.append_nil,
    flatten_singletons, List.length_append, List.length_singleton, List.length_map, Finset.length_toList]
  omega

theorem checkGateLayers_product (a : κ) (t : Bool) (w : Bits ι) :
    (((checkGateLayers a t w).flatten).map operator).prod = extractNativeCheck a (purePauliOperator t w) := by
  simp only [checkGateLayers, List.flatten_append, List.flatten_cons, List.flatten_nil, List.append_nil,
    flatten_singletons, List.map_append, List.prod_append, List.map_map, Function.comp_def,
    List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, operator]
  cases t
  · simp only [purePauliOperator, Bool.false_eq_true, if_false]
    rw [← controlledZCheck_factors a w]
    exact mul_assoc _ _ _
  · simp only [purePauliOperator, if_true]
    rw [← controlledXCheck_factors a w]
    exact mul_assoc _ _ _

end CheckExtractionGate

end

end QLDPCEncoding
