import QLDPCEncoding.Factorization
import QLDPCEncoding.PhysicalCNOT

/-!
# Binary transposition of an addressed CNOT circuit

Reversing the gate order and exchanging each control and target implements
the transpose. The same occupied work registers remain fixed.
-/

namespace QLDPCEncoding

open QEC.Coding

namespace CNOT

variable {W : Type*}

def exchange (gate : CNOT W) : CNOT W :=
  ⟨gate.target, gate.control, gate.distinct.symm⟩

theorem exchange_disjoint {a b : CNOT W} (h : a.Disjoint b) : a.exchange.Disjoint b.exchange :=
  ⟨h.2.1, h.1, h.2.2.2, h.2.2.1⟩

theorem Disjoint.symm {a b : CNOT W} (h : a.Disjoint b) : b.Disjoint a :=
  ⟨h.1.symm, h.2.1.symm, h.2.2.2.symm, h.2.2.1.symm⟩

/-- Every pair of gates in a layer acts on four different wires. -/
def ValidLayers (layers : List (List (CNOT W))) : Prop :=
  ∀ layer ∈ layers, layer.Pairwise Disjoint

variable [DecidableEq W]

def linear (gate : CNOT W) : Module.End Bit (Bits W) where
  toFun := gate.apply
  map_add' x y := by
    funext i
    by_cases hi : gate.target = i <;> simp [apply, hi] <;> abel
  map_smul' k x := by
    funext i
    by_cases hi : gate.target = i <;> simp [apply, hi, smul_eq_mul, mul_add]

def linearRun : List (CNOT W) → Module.End Bit (Bits W)
  | [] => LinearMap.id
  | g :: rest => (linearRun rest).comp g.linear

theorem linearRun_apply (gates : List (CNOT W)) (x : Bits W) : linearRun gates x = run gates x := by
  induction gates generalizing x with
  | nil => rfl
  | cons g gs ih => exact ih (g.apply x)

theorem linearRun_append (gates next : List (CNOT W)) :
    linearRun (gates ++ next) = (linearRun next).comp (linearRun gates) := by
  apply LinearMap.ext
  intro x
  simp only [LinearMap.comp_apply, linearRun_apply, run_append]

variable [Fintype W]

theorem transpose_linear (gate : CNOT W) : transpose gate.linear = gate.exchange.linear := by
  apply transpose_eq
  intro x y
  change wordPairing (gate.exchange.apply x) y = wordPairing x (gate.apply y)
  simp only [wordPairing_apply, dotProduct, apply, exchange, add_mul, mul_add,
    Finset.sum_add_distrib, ite_mul, mul_ite, zero_mul, mul_zero, Finset.sum_ite_eq,
    Finset.mem_univ, if_true]

theorem transpose_linearRun (gates : List (CNOT W)) :
    transpose (linearRun gates) = linearRun (gates.reverse.map exchange) := by
  induction gates with
  | nil => exact transpose_id
  | cons g gs ih =>
    rw [linearRun, transpose_comp, transpose_linear, ih, List.reverse_cons, List.map_append,
      linearRun_append]
    rfl

omit [DecidableEq W] [Fintype W] in
def transposeLayers (layers : List (List (CNOT W))) : List (List (CNOT W)) :=
  layers.reverse.map fun layer => layer.reverse.map exchange

omit [DecidableEq W] [Fintype W] in
theorem flatten_transposeLayers (layers : List (List (CNOT W))) :
    (transposeLayers layers).flatten = layers.flatten.reverse.map exchange := by
  induction layers with
  | nil => rfl
  | cons layer rest ih =>
    simp [transposeLayers, List.reverse_cons, List.reverse_append] at ih ⊢
    rw [ih]

omit [DecidableEq W] [Fintype W] in
@[simp] theorem transposeLayers_depth (layers : List (List (CNOT W))) :
    (transposeLayers layers).length = layers.length := by simp [transposeLayers]

omit [DecidableEq W] [Fintype W] in
@[simp] theorem transposeLayers_gateCount (layers : List (List (CNOT W))) :
    (transposeLayers layers).flatten.length = layers.flatten.length := by
  rw [flatten_transposeLayers, List.length_map, List.length_reverse]

omit [DecidableEq W] [Fintype W] in
theorem transposeLayers_valid {layers : List (List (CNOT W))} (h : ValidLayers layers) :
    ValidLayers (transposeLayers layers) := by
  intro layer hl
  obtain ⟨orig, ho, rfl⟩ := List.mem_map.mp hl
  have hrev : orig.reverse.Pairwise Disjoint :=
    List.pairwise_reverse.mpr ((h orig (List.mem_reverse.mp ho)).imp fun d => d.symm)
  exact hrev.map exchange fun _ _ h' => exchange_disjoint h'

theorem transpose_linearRun_layers (layers : List (List (CNOT W))) :
    transpose (linearRun layers.flatten) = linearRun (transposeLayers layers).flatten := by
  rw [transpose_linearRun, flatten_transposeLayers]

end CNOT

namespace CNOTProgram

variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

omit [Fintype I] [DecidableEq I] [DecidableEq J] in
theorem emit_valid (p : CNOTProgram I J) : CNOT.ValidLayers p.emit := by
  intro layer h
  obtain ⟨l, _, rfl⟩ := List.mem_map.mp h
  have hn : l.emit.Nodup := by cases l <;> exact GatePlacement.emit_nodup _ _
  exact List.Pairwise.imp_of_mem (fun ha hb hne => l.emit_gates_disjoint ha hb hne) hn

private theorem wordPairing_wires (x y : WorkState I J) :
    wordPairing (stateEquiv.symm x) (stateEquiv.symm y) =
      wordPairing x.1 y.1 + (wordPairing x.2.1 y.2.1 +
        (wordPairing x.2.2.1 y.2.2.1 + wordPairing x.2.2.2 y.2.2.2)) := by
  simp only [wordPairing_apply, dotProduct, Fintype.sum_sum_type]
  rfl

/-- A transposed shear exchanges the active input and target roles and
restores the same two borrowed banks. -/
theorem run_transpose_emit (p : CNOTProgram I J) (S : Bits I →ₗ[Bit] Bits J)
    (hrun : ∀ x y w, run p (x, y, w) = (x, y + S x, w)) (z : Bits (Wires I J)) :
    let s := stateEquiv (I := I) (J := J) z
    stateEquiv (CNOT.run (CNOT.transposeLayers p.emit).flatten z) =
      (s.1 + transpose S s.2.1, s.2.1, s.2.2) := by
  dsimp only
  rw [← CNOT.linearRun_apply, ← CNOT.transpose_linearRun_layers]
  apply stateEquiv.symm.injective
  rw [Equiv.symm_apply_apply]
  apply sub_eq_zero.mp
  apply dotProduct_eq_zero_iff.mp
  intro v
  rw [sub_dotProduct]
  change wordPairing (transpose (CNOT.linearRun p.emit.flatten) z) v -
    wordPairing (stateEquiv.symm _) v = 0
  rw [wordPairing_wordLinearMapTranspose, CNOT.linearRun_apply, run_emit]
  let a := stateEquiv (I := I) (J := J) z
  let b := stateEquiv (I := I) (J := J) v
  have hz : stateEquiv.symm a = z := stateEquiv.symm_apply_apply z
  have hv : stateEquiv.symm b = v := stateEquiv.symm_apply_apply v
  change wordPairing z (stateEquiv.symm (run p b)) -
    wordPairing (stateEquiv.symm (a.1 + transpose S a.2.1, a.2.1, a.2.2)) v = 0
  have hb : run p b = (b.1, b.2.1 + S b.1, b.2.2) := hrun b.1 b.2.1 b.2.2
  rw [hb, ← hz, ← hv, wordPairing_wires, wordPairing_wires]
  simp only [map_add, LinearMap.add_apply, wordPairing_wordLinearMapTranspose]
  abel

end CNOTProgram

end QLDPCEncoding
