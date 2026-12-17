import QLDPCEncoding.EmbeddedLayers
import QLDPCEncoding.LabelledFaces

/-!
# Parallel execution across disjoint line pairs

Each layer is repeated in separate coordinate fibers. This preserves
depth and multiplies the number of gates by the number of fibers.
-/

namespace QLDPCEncoding

namespace CNOT

variable {K W : Type*}

def fiberPlacement (k : K) : W ↪ K × W :=
  ⟨fun w => (k, w), fun _ _ h => congrArg Prod.snd h⟩

private def layerCopies (fibers : List K) (layer : List (CNOT W)) : List (CNOT (K × W)) :=
  fibers.flatMap fun k => layer.map (embed (fiberPlacement k))

private theorem layerCopies_length (fibers : List K) (layer : List (CNOT W)) :
    (layerCopies fibers layer).length = fibers.length * layer.length := by
  induction fibers with
  | nil => simp [layerCopies]
  | cons k ks ih =>
    change (layer.map (embed (fiberPlacement k)) ++ layerCopies ks layer).length = _
    rw [List.length_append, List.length_map, ih, List.length_cons, Nat.succ_mul, add_comm]

variable [DecidableEq K] [DecidableEq W]

private theorem run_layerCopies (fibers : List K) (layer : List (CNOT W)) (h : fibers.Nodup)
    (s : Bits (K × W)) (k : K) :
    run (layerCopies fibers layer) s ∘ fiberPlacement k =
      if k ∈ fibers then run layer (s ∘ fiberPlacement k) else s ∘ fiberPlacement k := by
  induction fibers generalizing s with
  | nil => simp [layerCopies, run]
  | cons a rest ih =>
    change run ((layer.map (embed (fiberPlacement a))) ++ layerCopies rest layer) s ∘ fiberPlacement k = _
    rw [run_append, ih (List.nodup_cons.mp h).2]
    by_cases ha : k = a
    · subst k
      simp [(List.nodup_cons.mp h).1, run_embed]
    · have he : run (layer.map (embed (fiberPlacement a))) s ∘ fiberPlacement k =
          s ∘ fiberPlacement k := by
        funext w
        exact run_embed_off _ _ _ _ (by
          rintro ⟨v, hv⟩
          exact ha (congrArg Prod.fst hv).symm)
      simp [ha, he]

variable (ks : List K)

/-- Run all copies in the same layers on disjoint fibers. -/
def parallelOn (layers : List (List (CNOT W))) : List (List (CNOT (K × W))) :=
  layers.map (layerCopies ks)

omit [DecidableEq K] [DecidableEq W] in
@[simp] theorem parallelOn_depth (layers : List (List (CNOT W))) :
    (parallelOn ks layers).length = layers.length := by simp [parallelOn]

omit [DecidableEq K] [DecidableEq W] in
@[simp] theorem parallelOn_gateCount (layers : List (List (CNOT W))) :
    (parallelOn ks layers).flatten.length = ks.length * layers.flatten.length := by
  induction layers with
  | nil => simp [parallelOn]
  | cons layer rest ih =>
    change ((layerCopies ks layer) ++
      (parallelOn ks rest).flatten).length = _
    rw [List.length_append, layerCopies_length,
      ih, List.flatten_cons, List.length_append, Nat.mul_add]

theorem run_parallelOn (hn : ks.Nodup) (ha : ∀ k, k ∈ ks) (layers : List (List (CNOT W))) (s : Bits (K × W)) (k : K) :
    run (parallelOn ks layers).flatten s ∘ fiberPlacement k =
      run layers.flatten (s ∘ fiberPlacement k) := by
  induction layers generalizing s with
  | nil => rfl
  | cons layer rest ih =>
    change run ((layerCopies ks layer) ++
      (parallelOn ks rest).flatten) s ∘ fiberPlacement k = run (layer ++ rest.flatten) _
    rw [run_append, run_append, ih, run_layerCopies _ _ hn]
    simp [ha]

/- The copied layer has independent endpoints within one fiber and disjoint
   first coordinates between different fibers. -/
omit [DecidableEq K] [DecidableEq W] in
theorem parallelOn_valid (hn : ks.Nodup) {layers : List (List (CNOT W))} (h : ValidLayers layers) :
    ValidLayers (parallelOn ks layers) := by
  intro layer hl
  obtain ⟨orig, ho, rfl⟩ := List.mem_map.mp hl
  rw [layerCopies, List.pairwise_flatMap]
  constructor
  · intro k _
    exact (h orig ho).map _ fun _ _ hd => embed_disjoint (fiberPlacement k) hd
  · refine List.Pairwise.imp ?_ hn
    intro k j he a ha b hb
    obtain ⟨u, _, rfl⟩ := List.mem_map.mp ha
    obtain ⟨v, _, rfl⟩ := List.mem_map.mp hb
    exact ⟨fun hh => he (congrArg Prod.fst hh), fun hh => he (congrArg Prod.fst hh),
      fun hh => he (congrArg Prod.fst hh), fun hh => he (congrArg Prod.fst hh)⟩

variable [Fintype K]

/-- Run all copies in the same layers on disjoint fibers. -/
noncomputable def parallelLayers (layers : List (List (CNOT W))) : List (List (CNOT (K × W))) :=
  layers.map (layerCopies (Finset.univ : Finset K).toList)

omit [DecidableEq K] [DecidableEq W] in
@[simp] theorem parallelLayers_depth (layers : List (List (CNOT W))) :
    (parallelLayers (K := K) layers).length = layers.length := by simp [parallelLayers]

omit [DecidableEq K] [DecidableEq W] in
@[simp] theorem parallelLayers_gateCount (layers : List (List (CNOT W))) :
    (parallelLayers (K := K) layers).flatten.length = Fintype.card K * layers.flatten.length := by
  simp only [show parallelLayers (K := K) layers =
    parallelOn (Finset.univ : Finset K).toList layers from rfl,
    parallelOn_gateCount, Finset.length_toList, Finset.card_univ]

theorem run_parallelLayers (layers : List (List (CNOT W))) (s : Bits (K × W)) (k : K) :
    run (parallelLayers (K := K) layers).flatten s ∘ fiberPlacement k =
      run layers.flatten (s ∘ fiberPlacement k) := by
  exact run_parallelOn _ (Finset.univ : Finset K).nodup_toList (by simp) layers s k

omit [DecidableEq K] [DecidableEq W] in
theorem parallelLayers_valid {layers : List (List (CNOT W))} (h : ValidLayers layers) :
    ValidLayers (parallelLayers (K := K) layers) := by
  exact parallelOn_valid _ (Finset.univ : Finset K).nodup_toList h

end CNOT

end QLDPCEncoding
