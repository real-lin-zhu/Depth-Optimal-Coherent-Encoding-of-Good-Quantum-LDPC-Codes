import QLDPCEncoding.AddresswiseAddition
import QLDPCEncoding.CleanAddition

/-!
# Copy the result of an in-place line circuit and undo it

The line circuit acts in the source and workspace registers. A single
matching copies its output into the target before the circuit is reversed.
-/

namespace QLDPCEncoding

noncomputable section

namespace CNOT

variable {I : Type}

def reverseLayers (layers : List (List (CNOT I))) : List (List (CNOT I)) := layers.reverse.map List.reverse

theorem flatten_reverseLayers (layers : List (List (CNOT I))) :
    (reverseLayers layers).flatten = layers.flatten.reverse := by
  induction layers with
  | nil => rfl
  | cons layer rest ih =>
    have hl : reverseLayers (layer :: rest) = reverseLayers rest ++ [layer.reverse] := by
      simp [reverseLayers, List.reverse_cons]
    simp only [hl, List.flatten_append, ih, List.flatten_cons, List.flatten_nil, List.append_nil,
      List.reverse_append]

theorem reverseLayers_valid {layers : List (List (CNOT I))} (h : ValidLayers layers) :
    ValidLayers (reverseLayers layers) := by
  intro layer hl
  obtain ⟨original, ho, rfl⟩ := List.mem_map.mp hl
  exact List.pairwise_reverse.mpr ((h original (List.mem_reverse.mp ho)).imp fun hh => hh.symm)

end CNOT

namespace CleanAddition

variable {I W : Type} [Fintype I] [DecidableEq I] [DecidableEq W]

private def inputWorkPlacement : I ⊕ W ↪ AdditionWires I I W where
  toFun := Sum.elim Sum.inl (fun w => .inr (.inr w))
  inj' := by rintro (i | w) (i' | w') h <;> simpa using h

private def copyPlacement : GatePlacement I I (AdditionWires I I W) where
  control := ⟨Sum.inl, Sum.inl_injective⟩
  target := ⟨fun i => .inr (.inl i), fun _ _ h => Sum.inl.inj (Sum.inr.inj h)⟩
  separate := fun _ _ => Sum.inl_ne_inr

private theorem run_inputWorkPlacement (layers : List (List (CNOT (I ⊕ W))))
    (x : Bits I) (y : Bits I) (w : Bits W) (x' : Bits I) (w' : Bits W)
    (h : CNOT.run layers.flatten (Sum.elim x w) = Sum.elim x' w') :
    CNOT.run (CNOT.embedLayers inputWorkPlacement layers).flatten (additionWord x y w) = additionWord x' y w' := by
  rw [CNOT.flatten_embedLayers]
  let e : I ⊕ W ↪ AdditionWires I I W := inputWorkPlacement
  have he := CNOT.run_embed e layers.flatten (additionWord x y w)
  have hw : additionWord x y w ∘ e = Sum.elim x w := by
    funext p
    cases p <;> rfl
  rw [hw, h] at he
  funext p
  rcases p with i | j | b
  · exact congrFun he (Sum.inl i)
  · apply CNOT.run_embed_off
    rintro ⟨p, hp⟩
    cases p <;> cases hp
  · exact congrFun he (Sum.inr b)

private theorem run_copyPlacement (x y : Bits I) (w : Bits W) :
    CNOT.run ((copyPlacement (W := W)).emit (Matching.ofEquiv (Equiv.refl I))) (additionWord x y w) =
      additionWord x (y + x) w := by
  let place : GatePlacement I I (AdditionWires I I W) := copyPlacement
  let m := Matching.ofEquiv (Equiv.refl I)
  funext p
  rcases p with i | j | b
  · apply GatePlacement.run_emit_off_target
    intro j
    exact Sum.inr_ne_inl
  · change CNOT.run (place.emit m) (additionWord x y w) (place.target j) = y j + x j
    rw [GatePlacement.run_emit_target]
    have he := congrFun (Matching.linear_ofEquiv (Equiv.refl I) x) j
    exact congrArg (y j + ·) he
  · apply GatePlacement.run_emit_off_target
    intro j
    exact fun h => Sum.inl_ne_inr (Sum.inr.inj h)

/-- Use the source and workspace of an in-place circuit to add its result to a target. -/
def ofInPlace (T : Bits I →ₗ[Bit] Bits I) (layers : List (List (CNOT (I ⊕ W))))
    (hv : CNOT.ValidLayers layers)
    (h : ∀ x, CNOT.run layers.flatten (Sum.elim x (0 : Bits W)) = Sum.elim (T x) 0) : CleanAddition T W where
  layers := CNOT.embedLayers inputWorkPlacement layers ++
    [copyPlacement.emit (Matching.ofEquiv (Equiv.refl I))] ++
    CNOT.embedLayers inputWorkPlacement (CNOT.reverseLayers layers)
  valid := by
    intro layer hl
    simp only [List.mem_append, List.mem_singleton] at hl
    rcases hl with (ha | rfl) | hb
    · exact CNOT.embedLayers_valid _ hv _ ha
    · exact List.Pairwise.imp_of_mem (fun hs ht hne => GatePlacement.emitted_gates_disjoint _ _ hs ht hne)
        (GatePlacement.emit_nodup _ _)
    · exact CNOT.embedLayers_valid _ (CNOT.reverseLayers_valid hv) _ hb
  run x y := by
    simp only [List.flatten_append, List.flatten_cons, List.flatten_nil, List.append_nil, CNOT.run_append]
    rw [run_inputWorkPlacement layers x y 0 (T x) 0 (h x), run_copyPlacement]
    have hback : CNOT.run (CNOT.reverseLayers layers).flatten (Sum.elim (T x) (0 : Bits W)) =
        Sum.elim x 0 := by
      rw [CNOT.flatten_reverseLayers, ← h x, CNOT.run_reverse_run]
    exact run_inputWorkPlacement _ _ _ _ _ _ hback

theorem ofInPlace_resources (T : Bits I →ₗ[Bit] Bits I) (layers : List (List (CNOT (I ⊕ W))))
    (hv : CNOT.ValidLayers layers)
    (h : ∀ x, CNOT.run layers.flatten (Sum.elim x (0 : Bits W)) = Sum.elim (T x) 0) :
    ((ofInPlace T layers hv h).layers.flatten).length = 2 * layers.flatten.length + Fintype.card I ∧
      (ofInPlace T layers hv h).layers.length = 2 * layers.length + 1 := by
  constructor
  · simp only [ofInPlace, List.flatten_append, List.flatten_cons, List.flatten_nil, List.append_nil,
      List.length_append, CNOT.embedLayers_gateCount, CNOT.flatten_reverseLayers, List.length_reverse,
      GatePlacement.length_emit]
    rw [show (Matching.ofEquiv (Equiv.refl I)).edges.card = Fintype.card I from by simp]
    omega
  · simp only [ofInPlace, List.length_append, List.length_singleton, CNOT.embedLayers_depth,
      CNOT.reverseLayers, List.length_map, List.length_reverse]
    omega

end CleanAddition

end

end QLDPCEncoding
