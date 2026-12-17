import QLDPCEncoding.BorrowedReadout
import QLDPCEncoding.AddresswiseAddition

namespace QLDPCEncoding.SparseReadout
noncomputable section
variable {I J W : Type} [Fintype I] [Fintype J]
  [DecidableEq I] [DecidableEq J] [DecidableEq W]

abbrev Bank (I J W : Type) := AdditionWires I J W
abbrev Wire (I J W : Type) := AdditionWires I J (Bank J J W)

def load : GatePlacement I J (Wire I J W) where
  control := ⟨Sum.inl, Sum.inl_injective⟩
  target := ⟨fun i => .inr (.inr (.inl i)), by intro a b h; simpa using h⟩
  separate := fun _ _ => Sum.inl_ne_inr

def readout : GatePlacement J J (Wire I J W) where
  control := ⟨fun j => .inr (.inr (.inr (.inl j))), by intro a b h; simpa using h⟩
  target := ⟨fun j => .inr (.inl j), by intro a b h; simpa using h⟩
  separate := fun _ _ h => Sum.inr_ne_inl (Sum.inr.inj h)

def place : Bank J J W ↪ Wire I J W :=
  ⟨fun w => .inr (.inr w), by intro a b h; simpa using h⟩

def copy (I : Type) [Fintype I] [DecidableEq I] := Matching.ofEquiv (Equiv.refl I)

def inject (x : Bits J) : Bits (Bank J J W) := additionWord x 0 0

def pick (w : Bits (Bank J J W)) : Bits J := fun j => w (.inr (.inl j))

variable (V : SparseLayers I J)

omit [Fintype I] [Fintype J] in
private theorem runLoad (x : Bits I) (y : Bits J) (w : Bits (Bank J J W)) :
    CNOT.run (load.emitLayers V).flatten (additionWord x y w) = additionWord x y (w + inject (V.linear x)) := by
  funext p
  rcases p with i | j | a | b | u
  · exact GatePlacement.run_emitLayers_off _ _ _ _ fun _ => Sum.inr_ne_inl
  · exact GatePlacement.run_emitLayers_off _ _ _ _ fun _ h => Sum.inr_ne_inl (Sum.inr.inj h)
  · let L := load (I := I) (J := J) (W := W)
    change CNOT.run (L.emitLayers V).flatten _ (L.target a) = w (.inl a) + V.linear x a
    exact L.run_emitLayers_target V _ a
  · rw [GatePlacement.run_emitLayers_off _ _ _ _ (by intro a h; cases h)]
    exact (add_zero _).symm
  · rw [GatePlacement.run_emitLayers_off _ _ _ _ (by intro a h; cases h)]
    exact (add_zero _).symm

omit [Fintype I] in
private theorem runRead (x : Bits I) (y : Bits J) (w : Bits (Bank J J W)) :
    CNOT.run (readout.emit (copy J)) (additionWord x y w) = additionWord x (y + pick w) w := by
  funext p
  rcases p with i | j | a
  · exact GatePlacement.run_emit_off_target _ _ _ _ fun _ => Sum.inr_ne_inl
  · let L := readout (I := I) (J := J) (W := W)
    change CNOT.run (L.emit _) _ (L.target j) = y j + pick w j
    rw [GatePlacement.run_emit_target]
    exact congrArg (y j + ·) (congrFun (Matching.linear_ofEquiv (Equiv.refl J) (pick w)) j)
  · exact GatePlacement.run_emit_off_target _ _ _ _ fun _ h => Sum.inl_ne_inr (Sum.inr.inj h)

omit [Fintype I] [Fintype J] in
private theorem runWork (x : Bits I) (y : Bits J) (w : Bits (Bank J J W))
    (A : List (List (CNOT (Bank J J W)))) :
    CNOT.run (CNOT.embedLayers place A).flatten (additionWord x y w) =
      additionWord x y (CNOT.run A.flatten w) := by
  rw [CNOT.flatten_embedLayers]
  funext p
  rcases p with i | j | a
  · apply CNOT.run_embed_off; rintro ⟨b,h⟩; cases h
  · apply CNOT.run_embed_off; rintro ⟨b,h⟩; cases h
  · exact congrFun (CNOT.run_embed place A.flatten (additionWord x y w)) a

variable (A : List (List (CNOT (Bank J J W))))

def pass : List (List (CNOT (Wire I J W))) :=
  CNOT.embedLayers place A ++ [readout.emit (copy J)] ++ CNOT.embedLayers place (CNOT.reverseLayers A)

def circuit : List (List (CNOT (Wire I J W))) :=
  load.emitLayers V ++ pass A ++ load.emitLayers V ++ pass A

omit [Fintype I] in
theorem passRun (x : Bits I) (y : Bits J) (w : Bits (Bank J J W)) :
    CNOT.run (pass A).flatten (additionWord x y w) =
      additionWord x (y + pick (CNOT.run A.flatten w)) w := by
  simp only [pass,List.flatten_append,List.flatten_cons,List.flatten_nil,List.append_nil,
    CNOT.run_append,runWork,runRead,CNOT.flatten_reverseLayers,CNOT.run_reverse_run]

omit [Fintype I] in
/-- Lemma 9 for physical gates. The work value is universally quantified. -/
theorem run (x : Bits I) (y : Bits J) (w : Bits (Bank J J W)) :
    CNOT.run (circuit V A).flatten (additionWord x y w) =
      additionWord x (y + pick (CNOT.run A.flatten (inject (V.linear x)))) w := by
  simp only [circuit,List.flatten_append,
    CNOT.run_append,runLoad V,passRun,add_assoc w,binary_add_self,add_zero]
  rw [← CNOT.linearRun_apply, map_add, CNOT.linearRun_apply, CNOT.linearRun_apply]
  have hp (v u : Bits (Bank J J W)) : pick (v+u) = pick v + pick u := rfl
  rw [hp,add_assoc y,add_right_comm, binary_add_self,zero_add]

omit [Fintype I] in
theorem valid (hv : CNOT.ValidLayers A) : CNOT.ValidLayers (circuit V A) := by
  have hc {K : Type} [DecidableEq K] [Fintype K] (P : GatePlacement K K (Wire I J W)) :
      (P.emit (copy K)).Pairwise CNOT.Disjoint :=
    List.Pairwise.imp_of_mem (fun hs ht hne => GatePlacement.emitted_gates_disjoint _ _ hs ht hne)
        (GatePlacement.emit_nodup _ _)
  have hp : CNOT.ValidLayers (pass (I := I) A) := by
    intro layer h
    simp only [pass,List.mem_append,List.mem_singleton] at h
    rcases h with (ha | rfl) | hb
    · exact CNOT.embedLayers_valid _ hv _ ha
    · exact hc _
    · exact CNOT.embedLayers_valid _ (CNOT.reverseLayers_valid hv) _ hb
  intro layer h
  simp only [circuit,List.mem_append] at h
  rcases h with ((h₁ | ha) | h₂) | hb
  · exact load.emitLayers_valid V _ h₁
  · exact hp _ ha
  · exact load.emitLayers_valid V _ h₂
  · exact hp _ hb

omit [Fintype I] in
theorem resources :
    (circuit V A).flatten.length = 4 * A.flatten.length + 2 * V.gateCount + 2 * Fintype.card J ∧
    (circuit V A).length = 4 * A.length + 2 * V.length + 2 := by
  constructor
  · simp only [circuit,pass,List.flatten_append,List.flatten_cons,List.flatten_nil,List.append_nil,
      List.length_append, CNOT.embedLayers_gateCount,CNOT.flatten_reverseLayers,List.length_reverse,
      GatePlacement.emitLayers_size,GatePlacement.length_emit,copy]
    simp
    omega
  · simp only [circuit, pass, List.length_append, GatePlacement.emitLayers_length,CNOT.embedLayers_depth,CNOT.reverseLayers,List.length_map,List.length_reverse,List.length_singleton]
    omega

omit [Fintype I] in
/-- An arbitrary clean adder becomes an adder with occupied work bits. -/
theorem fromClean {T : Bits J →ₗ[Bit] Bits J} (D : CleanAddition T W)
    (x : Bits I) (y : Bits J) (w : Bits (Bank J J W)) :
    CNOT.run (circuit V D.layers).flatten (additionWord x y w) =
      additionWord x (y + T (V.linear x)) w := by
  rw [run,inject,D.run,zero_add]
  rfl

end
end QLDPCEncoding.SparseReadout
