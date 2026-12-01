import QLDPCEncoding.NativeOrderedTerms
import QLDPCEncoding.ParallelLineCircuit

/-!
# Ordered execution across pairs of physical lines

Each layer is copied in the supplied order of the line pairs. The two
batches use the same physical wires, exchanging the active line and its
workspace between batches. Address decoding commutes with this placement.
-/

namespace QLDPCEncoding.OrderedLineCircuit

open CNOTProgram

variable {K W V : Type} {n : ℕ}

private def copies (fibers : List K) (layer : List (CNOT W)) : List (CNOT (K × W)) :=
  fibers.flatMap fun k => layer.map (CNOT.embed (CNOT.fiberPlacement k))

/-- Emit the copies within each layer in a fixed order of the fibers. -/
def parallelLayers (order : Fin n ≃ K) (layers : List (List (CNOT W))) :
    List (List (CNOT (K × W))) :=
  layers.map (copies (OrderedTranslationTerms.enumerate order))

theorem parallel_depth (order : Fin n ≃ K) (layers : List (List (CNOT W))) :
    (parallelLayers order layers).length = layers.length := by
  simp [parallelLayers]

private theorem length_copies (fibers : List K) (layer : List (CNOT W)) :
    (copies fibers layer).length = fibers.length * layer.length := by
  induction fibers with
  | nil => simp [copies]
  | cons k ks ih =>
    change (layer.map (CNOT.embed (CNOT.fiberPlacement k)) ++ copies ks layer).length = _
    rw [List.length_append, List.length_map, ih, List.length_cons, Nat.succ_mul, add_comm]

theorem parallel_gateCount (order : Fin n ≃ K) (layers : List (List (CNOT W))) :
    (parallelLayers order layers).flatten.length = n * layers.flatten.length := by
  induction layers with
  | nil => simp [parallelLayers]
  | cons layer rest ih =>
    change (copies (OrderedTranslationTerms.enumerate order) layer ++
      (parallelLayers order rest).flatten).length = _
    rw [List.length_append, length_copies, ih, List.flatten_cons, List.length_append, Nat.mul_add]
    simp [OrderedTranslationTerms.enumerate]

theorem parallel_valid (order : Fin n ≃ K) {layers : List (List (CNOT W))}
    (h : CNOT.ValidLayers layers) : CNOT.ValidLayers (parallelLayers order layers) := by
  intro layer hl
  obtain ⟨orig, ho, rfl⟩ := List.mem_map.mp hl
  rw [copies, List.pairwise_flatMap]
  constructor
  · intro k _
    exact (h orig ho).map _ fun _ _ hd => CNOT.embed_disjoint (CNOT.fiberPlacement k) hd
  · refine List.Pairwise.imp ?_ (OrderedTranslationTerms.enumerate_nodup order)
    intro k j he a ha b hb
    obtain ⟨u, _, rfl⟩ := List.mem_map.mp ha
    obtain ⟨v, _, rfl⟩ := List.mem_map.mp hb
    exact ⟨fun hh => he (congrArg Prod.fst hh), fun hh => he (congrArg Prod.fst hh),
      fun hh => he (congrArg Prod.fst hh), fun hh => he (congrArg Prod.fst hh)⟩

section Action

variable [DecidableEq K] [DecidableEq W] [DecidableEq V]

private theorem run_copies (fibers : List K) (layer : List (CNOT W)) (h : fibers.Nodup)
    (s : Bits (K × W)) (k : K) :
    CNOT.run (copies fibers layer) s ∘ CNOT.fiberPlacement k =
      if k ∈ fibers then CNOT.run layer (s ∘ CNOT.fiberPlacement k)
      else s ∘ CNOT.fiberPlacement k := by
  induction fibers generalizing s with
  | nil => simp [copies, CNOT.run]
  | cons a rest ih =>
    change CNOT.run ((layer.map (CNOT.embed (CNOT.fiberPlacement a))) ++ copies rest layer) s ∘
      CNOT.fiberPlacement k = _
    rw [CNOT.run_append, ih (List.nodup_cons.mp h).2]
    by_cases ha : k = a
    · subst k
      simp [(List.nodup_cons.mp h).1, CNOT.run_embed]
    · have he : CNOT.run (layer.map (CNOT.embed (CNOT.fiberPlacement a))) s ∘ CNOT.fiberPlacement k =
          s ∘ CNOT.fiberPlacement k := by
        funext w
        exact CNOT.run_embed_off _ _ _ _ (by
          rintro ⟨v, hv⟩
          exact ha (congrArg Prod.fst hv).symm)
      simp [ha, he]

omit [DecidableEq V] in
theorem run_parallel (order : Fin n ≃ K) (layers : List (List (CNOT W)))
    (s : Bits (K × W)) (k : K) :
    CNOT.run (parallelLayers order layers).flatten s ∘ CNOT.fiberPlacement k =
      CNOT.run layers.flatten (s ∘ CNOT.fiberPlacement k) := by
  induction layers generalizing s with
  | nil => rfl
  | cons layer rest ih =>
    change CNOT.run (copies (OrderedTranslationTerms.enumerate order) layer ++
      (parallelLayers order rest).flatten) s ∘ CNOT.fiberPlacement k =
      CNOT.run (layer ++ rest.flatten) _
    rw [CNOT.run_append, CNOT.run_append, ih,
      run_copies _ _ (OrderedTranslationTerms.enumerate_nodup order)]
    simp [OrderedTranslationTerms.mem_enumerate order k]

omit [DecidableEq K] in
/-- Equal actions on a register still agree after placing it among other wires. -/
theorem run_placement_congr (place : W ↪ V) (first second : List (List (CNOT W)))
    (h : ∀ x, CNOT.run first.flatten x = CNOT.run second.flatten x) (x : Bits V) :
    CNOT.run (CNOT.embedLayers place first).flatten x =
      CNOT.run (CNOT.embedLayers place second).flatten x := by
  rw [CNOT.flatten_embedLayers, CNOT.flatten_embedLayers]
  funext w
  by_cases hw : w ∈ Set.range place
  · obtain ⟨u, rfl⟩ := hw
    have ha := congrFun (CNOT.run_embed place first.flatten x) u
    have hb := congrFun (CNOT.run_embed place second.flatten x) u
    exact ha.trans ((congrFun (h (x ∘ place)) u).trans hb.symm)
  · rw [CNOT.run_embed_off _ _ _ _ hw, CNOT.run_embed_off _ _ _ _ hw]

end Action

variable {I J L : Type}

def emitLines (order : Fin n ≃ K) (pair : K × Bool ≃ L) (banks : Bool × J ↪ I ⊕ J)
    (layers : List (List (CNOT (Wires I J)))) : List (List (CNOT (L × (I ⊕ J)))) :=
  CNOT.embedLayers (linePairPlacement pair).toEmbedding
    (parallelLayers order (pairSchedule banks layers))

theorem emitLines_depth (order : Fin n ≃ K) (pair : K × Bool ≃ L) (banks : Bool × J ↪ I ⊕ J)
    (layers : List (List (CNOT (Wires I J)))) :
    (emitLines order pair banks layers).length = 2 * layers.length := by
  rw [emitLines, CNOT.embedLayers_depth, parallel_depth, pairSchedule_depth]

theorem emitLines_gateCount (order : Fin n ≃ K) (pair : K × Bool ≃ L) (banks : Bool × J ↪ I ⊕ J)
    (layers : List (List (CNOT (Wires I J)))) :
    (emitLines order pair banks layers).flatten.length = 2 * n * layers.flatten.length := by
  rw [emitLines, CNOT.embedLayers_gateCount, parallel_gateCount, pairSchedule_gateCount]
  ring

theorem emitLines_valid (order : Fin n ≃ K) (pair : K × Bool ≃ L) (banks : Bool × J ↪ I ⊕ J)
    {layers : List (List (CNOT (Wires I J)))} (h : CNOT.ValidLayers layers) :
    CNOT.ValidLayers (emitLines order pair banks layers) :=
  CNOT.embedLayers_valid _ (parallel_valid order (pairSchedule_valid banks h))

section Relabel

variable {I' J' T : Type}

theorem embedLayers_comp (d : W ↪ V) (e : V ↪ T) (layers : List (List (CNOT W))) :
    CNOT.embedLayers e (CNOT.embedLayers d layers) = CNOT.embedLayers (d.trans e) layers := by
  simp only [CNOT.embedLayers, List.map_map, Function.comp_def]
  rfl

private theorem embed_parallelLayers (d : W ↪ V) (order : Fin n ≃ K)
    (layers : List (List (CNOT W))) :
    CNOT.embedLayers ((Function.Embedding.refl K).prodMap d) (parallelLayers order layers) =
      parallelLayers order (CNOT.embedLayers d layers) := by
  have hc (fibers : List K) (layer : List (CNOT W)) :
      (copies fibers layer).map (CNOT.embed ((Function.Embedding.refl K).prodMap d)) =
        copies fibers (layer.map (CNOT.embed d)) := by
    induction fibers with
    | nil => rfl
    | cons k rest ih =>
      change ((layer.map (CNOT.embed (CNOT.fiberPlacement k))) ++ copies rest layer).map
        (CNOT.embed ((Function.Embedding.refl K).prodMap d)) =
        (layer.map (CNOT.embed d)).map (CNOT.embed (CNOT.fiberPlacement k)) ++
          copies rest (layer.map (CNOT.embed d))
      rw [List.map_append, ih, List.map_map, List.map_map]
      rfl
  simp only [CNOT.embedLayers, parallelLayers, List.map_map, Function.comp_def, hc]

private theorem embed_pairSchedule (f : I ≃ I') (g : J ≃ J')
    (e : Bool × J ↪ I ⊕ J) (e' : Bool × J' ↪ I' ⊕ J')
    (he : ∀ b j, (f.sumCongr g) (e (b, j)) = e' (b, g j))
    (layers : List (List (CNOT (Wires I J)))) :
    CNOT.embedLayers ((Equiv.refl Bool).prodCongr (f.sumCongr g)).toEmbedding (pairSchedule e layers) =
      pairSchedule e' (CNOT.embedLayers (f.sumCongr (g.sumCongr (g.sumCongr g))).toEmbedding layers) := by
  let d := ((Equiv.refl Bool).prodCongr (f.sumCongr g)).toEmbedding
  let w := (f.sumCongr (g.sumCongr (g.sumCongr g))).toEmbedding
  have hs (active : Bool) :
      (pairPlacement e active).trans d = w.trans (pairPlacement e' active) := by
    apply Function.Embedding.ext
    intro u
    rcases u with i | j | u | v
    · rfl
    · rfl
    · exact congrArg (fun z => (!active, z)) (he false u)
    · exact congrArg (fun z => (!active, z)) (he true v)
  have hx (active : Bool) :
      CNOT.embedLayers d (CNOT.embedLayers (pairPlacement e active) layers) =
        CNOT.embedLayers (pairPlacement e' active) (CNOT.embedLayers w layers) := by
    rw [embedLayers_comp, hs, ← embedLayers_comp]
  change CNOT.embedLayers d
    (CNOT.embedLayers (pairPlacement e false) layers ++ CNOT.embedLayers (pairPlacement e true) layers) =
      CNOT.embedLayers (pairPlacement e' false) (CNOT.embedLayers w layers) ++
        CNOT.embedLayers (pairPlacement e' true) (CNOT.embedLayers w layers)
  have hadd (a b : List (List (CNOT (PairWire I J)))) :
      CNOT.embedLayers d (a ++ b) = CNOT.embedLayers d a ++ CNOT.embedLayers d b := List.map_append
  rw [hadd, hx false, hx true]

/-- Relabelling the input and target addresses can be done after placement. -/
theorem emitLines_natural (order : Fin n ≃ K) (pair : K × Bool ≃ L) (f : I ≃ I') (g : J ≃ J')
    (e : Bool × J ↪ I ⊕ J) (e' : Bool × J' ↪ I' ⊕ J')
    (he : ∀ b j, (f.sumCongr g) (e (b, j)) = e' (b, g j))
    (layers : List (List (CNOT (Wires I J)))) :
    CNOT.embedLayers ((Equiv.refl L).prodCongr (f.sumCongr g)).toEmbedding (emitLines order pair e layers) =
      emitLines order pair e' (CNOT.embedLayers (f.sumCongr (g.sumCongr (g.sumCongr g))).toEmbedding layers) := by
  let d := ((Equiv.refl L).prodCongr (f.sumCongr g)).toEmbedding
  let b := ((Equiv.refl Bool).prodCongr (f.sumCongr g)).toEmbedding
  have hp : (linePairPlacement (I := I) (J := J) pair).toEmbedding.trans d =
      ((Function.Embedding.refl K).prodMap b).trans (linePairPlacement pair).toEmbedding := by
    apply Function.Embedding.ext
    rintro ⟨k, side, w⟩
    rfl
  unfold emitLines
  rw [embedLayers_comp, hp, ← embedLayers_comp, embed_parallelLayers, embed_pairSchedule f g e e' he]

end Relabel

variable [Fintype K] [Fintype L] [DecidableEq K] [DecidableEq L] [DecidableEq I] [DecidableEq J]

omit [Fintype L] in
/-- The ordered schedule has the action of the established two-batch
line circuit whenever the supplied single-line actions agree. -/
theorem run_emitLines_eq (order : Fin n ≃ K) (pair : K × Bool ≃ L) (banks : Bool × J ↪ I ⊕ J)
    (first second : List (List (CNOT (Wires I J))))
    (h : ∀ x, CNOT.run first.flatten x = CNOT.run second.flatten x) (x : Bits (L × (I ⊕ J))) :
    CNOT.run (emitLines order pair banks first).flatten x =
      CNOT.run (lineSchedule pair banks second).flatten x := by
  have hp (z : Bits (PairWire I J)) :
      CNOT.run (pairSchedule banks first).flatten z = CNOT.run (pairSchedule banks second).flatten z := by
    simp only [pairSchedule, List.flatten_append, CNOT.run_append]
    rw [run_placement_congr (pairPlacement banks false) first second h,
      run_placement_congr (pairPlacement banks true) first second h]
  unfold emitLines lineSchedule
  apply run_placement_congr
  intro s
  funext ⟨k, w⟩
  have ha := congrFun (run_parallel order (pairSchedule banks first) s k) w
  have hb := congrFun (CNOT.run_parallelLayers (pairSchedule banks second) s k) w
  exact ha.trans ((congrFun (hp (s ∘ CNOT.fiberPlacement k)) w).trans hb.symm)

end QLDPCEncoding.OrderedLineCircuit
