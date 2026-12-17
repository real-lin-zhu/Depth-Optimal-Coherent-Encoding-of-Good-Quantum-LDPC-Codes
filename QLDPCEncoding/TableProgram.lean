import QLDPCEncoding.BorrowedReadout

/-! Table schedules and the two levels of uncomputation in Appendix E.4.
A forward schedule may retain arbitrary intermediate tables. Publishing
an indexed selection of its final bits clears all those tables at once. -/

namespace QLDPCEncoding
noncomputable section

structure TableProgram (W : Type) where
  layers : List (List (CNOT W))
  valid : CNOT.ValidLayers layers

namespace TableProgram
open BorrowedReadout
variable {W I J U : Type}

def gates (P : TableProgram W) := P.layers.flatten.length
def depth (P : TableProgram W) := P.layers.length

def run [DecidableEq W] (P : TableProgram W) (v : Bits W) :=
  CNOT.run P.layers.flatten v

def seq (P Q : TableProgram W) : TableProgram W where
  layers := P.layers ++ Q.layers
  valid l h := (List.mem_append.mp h).elim (P.valid l) (Q.valid l)

@[simp] theorem seqRun [DecidableEq W] (P Q : TableProgram W) (v : Bits W) :
    (P.seq Q).run v = Q.run (P.run v) := by
  simp [run,seq,CNOT.run_append]

@[simp] theorem seqGates (P Q : TableProgram W) :
    (P.seq Q).gates = P.gates + Q.gates := by simp [gates,seq]
@[simp] theorem seqDepth (P Q : TableProgram W) :
    (P.seq Q).depth = P.depth + Q.depth := by simp [depth,seq]

def schedule : List (TableProgram W) → TableProgram W
  | [] => ⟨[],by simp [CNOT.ValidLayers]⟩
  | p :: ps => p.seq (schedule ps)

theorem scheduleRun [DecidableEq W] (ps : List (TableProgram W)) (v : Bits W) :
    (schedule ps).run v = ps.foldl (fun t p => p.run t) v := by
  induction ps generalizing v with
  | nil => rfl
  | cons p ps ih => simp [schedule,ih]

theorem scheduleCost (ps : List (TableProgram W)) :
    (schedule ps).gates = (ps.map gates).sum ∧
    (schedule ps).depth = (ps.map depth).sum := by
  induction ps with
  | nil => exact ⟨rfl,rfl⟩
  | cons p ps ih => simp [schedule,ih]

def place (e : I ↪ W) (P : TableProgram I) : TableProgram W :=
  ⟨CNOT.embedLayers e P.layers,CNOT.embedLayers_valid e P.valid⟩

@[simp] theorem placeGates (e : I ↪ W) (P : TableProgram I) :
    (P.place e).gates = P.gates := CNOT.embedLayers_gateCount _ _
@[simp] theorem placeDepth (e : I ↪ W) (P : TableProgram I) :
    (P.place e).depth = P.depth := CNOT.embedLayers_depth _ _

variable [DecidableEq W] [DecidableEq I] [DecidableEq J] [DecidableEq U]

theorem placeRun (e : I ↪ W) (P : TableProgram I) (v : Bits W) :
    (P.place e).run v ∘ e = P.run (v ∘ e) := by
  rw [run,place,CNOT.flatten_embedLayers]
  exact CNOT.run_embed _ _ _

omit [DecidableEq I] in
theorem placeOff (e : I ↪ W) (P : TableProgram I) (v : Bits W) (w : W)
    (h : w ∉ Set.range e) : (P.place e).run v w = v w := by
  rw [run,place,CNOT.flatten_embedLayers]
  exact CNOT.run_embed_off _ _ _ _ h

def stage {T : Bits I →ₗ[Bit] Bits J} (A : CleanAddition T U) :
    TableProgram (AdditionWires I J U) := ⟨A.layers,A.valid⟩

/-- A combine may use the same temporary wires as earlier combines.
Its inputs and every bit outside the placement are preserved. -/
theorem stageRun {T : Bits I →ₗ[Bit] Bits J} (A : CleanAddition T U)
    (e : AdditionWires I J U ↪ W) (v : Bits W) (x : Bits I) (y : Bits J)
    (h : v ∘ e = additionWord x y 0) :
    let z := ((stage A).place e).run v
    z ∘ e = additionWord x (y + T x) 0 ∧ ∀ w ∉ Set.range e, z w = v w := by
  refine ⟨?_,fun w hw => placeOff _ _ _ _ hw⟩
  rw [placeRun,h]
  exact A.run x y

def bank : I ⊕ W ↪ AdditionWires I J W where
  toFun := Sum.elim Sum.inl (fun w => .inr (.inr w))
  inj' := by rintro (i|w) (j|u) h <;> simp at h <;> simp [h]

def put (e : J ↪ I ⊕ W) : GatePlacement J J (AdditionWires I J W) where
  control := e.trans bank
  target := ⟨fun j => .inr (.inl j),by intro a b h; simpa using h⟩
  separate j k := by
    change bank (e j) ≠ _
    cases e j <;> intro h <;> cases h

def join (v : Bits (I ⊕ W)) (y : Bits J) : Bits (AdditionWires I J W) :=
  additionWord (v ∘ Sum.inl) y (v ∘ Sum.inr)

omit [DecidableEq I] [DecidableEq J] [DecidableEq W] in
theorem joinBank (v : Bits (I ⊕ W)) (y : Bits J) :
    join v y ∘ bank = v := by funext t; cases t <;> rfl

theorem onBank (P : TableProgram (I ⊕ W)) (v : Bits (I ⊕ W)) (y : Bits J) :
    (P.place bank).run (join v y) = join (P.run v) y := by
  have h := placeRun (bank (I := I) (J := J) (W := W)) P (join v y)
  rw [joinBank] at h
  funext t
  rcases t with i|j|w
  · exact congrFun h (.inl i)
  · apply placeOff; rintro ⟨i|w,he⟩ <;> cases he
  · exact congrFun h (.inr w)

variable [Fintype J]

theorem putRun (e : J ↪ I ⊕ W) (v : Bits (I ⊕ W)) (y : Bits J) :
    CNOT.run ((put e).emit (copy J)) (join v y) = join v (y + v ∘ e) := by
  funext t
  rcases t with i|j|w
  · exact GatePlacement.run_emit_off_target _ _ _ _ fun _ => Sum.inr_ne_inl
  · have h := (put e).run_emit_target (copy J) (join v y) j
    rw [copy,Matching.linear_ofEquiv] at h
    have he : join v y ∘ (put e).control = v ∘ e := congrArg (fun f => f ∘ e) (joinBank v y)
    rw [he] at h
    exact h
  · exact GatePlacement.run_emit_off_target _ _ _ _ fun _ h => Sum.inl_ne_inr (Sum.inr.inj h)

def undo (P : TableProgram W) : TableProgram W :=
  ⟨CNOT.reverseLayers P.layers,CNOT.reverseLayers_valid P.valid⟩

theorem undoRun (P : TableProgram W) (v : Bits W) : P.undo.run (P.run v) = v := by
  simp only [undo,run,CNOT.flatten_reverseLayers,CNOT.run_reverse_run]

def publish (P : TableProgram (I ⊕ W)) (e : J ↪ I ⊕ W) :
    TableProgram (AdditionWires I J W) :=
  ((P.place bank).seq ⟨[(put e).emit (copy J)],by
    intro l h
    obtain rfl := List.mem_singleton.mp h
    exact List.Pairwise.imp_of_mem (fun ha hb hne =>
      GatePlacement.emitted_gates_disjoint _ _ ha hb hne) (GatePlacement.emit_nodup _ _)⟩).seq
    (P.undo.place bank)

theorem publishRun (P : TableProgram (I ⊕ W)) (e : J ↪ I ⊕ W)
    (v : Bits (I ⊕ W)) (y : Bits J) :
    (P.publish e).run (join v y) = join v (y + P.run v ∘ e) := by
  rw [publish,seqRun,seqRun,onBank]
  change (P.undo.place bank).run
    (CNOT.run [(put e).emit (copy J)].flatten (join (P.run v) y)) = _
  rw [List.flatten_singleton,putRun,onBank,undoRun]

omit [DecidableEq W] [DecidableEq I] in
theorem publishCost (P : TableProgram (I ⊕ W)) (e : J ↪ I ⊕ W) :
    (P.publish e).gates = 2*P.gates + Fintype.card J ∧
    (P.publish e).depth = 2*P.depth + 1 := by
  simp only [publish,seqGates,seqDepth,placeGates,placeDepth]
  simp only [gates,depth,undo,CNOT.flatten_reverseLayers,List.flatten_singleton,
    List.length_singleton,List.length_reverse,GatePlacement.length_emit,copy,Matching.card_ofEquiv]
  simp only [CNOT.reverseLayers,List.length_map,List.length_reverse]
  constructor <;> omega

/-- No conditions on internal garbage, only the selected bits at the end. -/
theorem clean (P : TableProgram (I ⊕ W)) (e : J ↪ I ⊕ W)
    (T : Bits I →ₗ[Bit] Bits J) (h : ∀ x, P.run (Sum.elim x 0) ∘ e = T x) :
    ∃ A : CleanAddition T W, A.layers.flatten.length = 2*P.gates + Fintype.card J ∧
      A.layers.length = 2*P.depth + 1 := by
  refine ⟨⟨(P.publish e).layers,(P.publish e).valid,?_⟩,publishCost P e⟩
  intro x y
  have he := publishRun P e (Sum.elim x 0) y
  rw [h] at he
  exact he

end TableProgram
end
end QLDPCEncoding
