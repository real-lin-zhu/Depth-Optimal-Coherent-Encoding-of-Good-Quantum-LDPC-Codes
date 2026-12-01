import QLDPCEncoding.PairedLineCircuit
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
  induction layers with
  | nil => simp [parallelLayers]
  | cons layer rest ih =>
    change ((layerCopies (Finset.univ : Finset K).toList layer) ++
      (parallelLayers (K := K) rest).flatten).length = _
    rw [List.length_append, layerCopies_length, Finset.length_toList, Finset.card_univ,
      ih, List.flatten_cons, List.length_append, Nat.mul_add]

theorem run_parallelLayers (layers : List (List (CNOT W))) (s : Bits (K × W)) (k : K) :
    run (parallelLayers (K := K) layers).flatten s ∘ fiberPlacement k =
      run layers.flatten (s ∘ fiberPlacement k) := by
  induction layers generalizing s with
  | nil => rfl
  | cons layer rest ih =>
    change run ((layerCopies (Finset.univ : Finset K).toList layer) ++
      (parallelLayers (K := K) rest).flatten) s ∘ fiberPlacement k = run (layer ++ rest.flatten) _
    rw [run_append, run_append, ih, run_layerCopies _ _ (Finset.univ : Finset K).nodup_toList]
    simp

/- The copied layer has independent endpoints within one fiber and disjoint
   first coordinates between different fibers. -/
omit [DecidableEq K] [DecidableEq W] in
theorem parallelLayers_valid {layers : List (List (CNOT W))} (h : ValidLayers layers) :
    ValidLayers (parallelLayers (K := K) layers) := by
  intro layer hl
  obtain ⟨orig, ho, rfl⟩ := List.mem_map.mp hl
  rw [layerCopies, List.pairwise_flatMap]
  constructor
  · intro k _
    exact (h orig ho).map _ fun _ _ hd => embed_disjoint (fiberPlacement k) hd
  · refine List.Pairwise.imp ?_ (Finset.univ : Finset K).nodup_toList
    intro k j he a ha b hb
    obtain ⟨u, _, rfl⟩ := List.mem_map.mp ha
    obtain ⟨v, _, rfl⟩ := List.mem_map.mp hb
    exact ⟨fun hh => he (congrArg Prod.fst hh), fun hh => he (congrArg Prod.fst hh),
      fun hh => he (congrArg Prod.fst hh), fun hh => he (congrArg Prod.fst hh)⟩

end CNOT

namespace PairedLabels

variable {A G : Type*} [Fintype A] [Group G]

/-- Choose the earlier member of each inverse-label pair in a numbering. -/
def pairRepresentatives (L : PairedLabels A G) (number : A ≃ Fin (Fintype.card A)) :=
  {a : A // number a < number (L.inverse a)}

/-- The fixed-point-free inverse-label pairing covers every physical line. -/
noncomputable def pairEquiv (L : PairedLabels A G) (number : A ≃ Fin (Fintype.card A)) :
    L.pairRepresentatives number × Bool ≃ A :=
  Equiv.ofBijective (fun (p : L.pairRepresentatives number × Bool) =>
    if p.2 then L.inverse p.1.val else p.1.val) (by
      constructor
      · rintro ⟨a, p⟩ ⟨b, q⟩ h
        cases p <;> cases q <;> simp only [Bool.false_eq_true, eq_self, if_false, if_true] at h
        · exact congrArg (fun u => (u, false)) (Subtype.ext h)
        · exfalso
          have he : L.inverse a.val = b.val := by rw [h, L.involutive b.val]
          have hab : number a.val < number b.val := by simpa only [he] using a.property
          have hba : number b.val < number a.val := by simpa only [← h] using b.property
          exact (not_lt_of_ge hab.le) hba
        · exfalso
          have he : L.inverse b.val = a.val := by rw [← h, L.involutive a.val]
          have hba : number b.val < number a.val := by simpa only [he] using b.property
          have hab : number a.val < number b.val := by simpa only [h] using a.property
          exact (not_lt_of_ge hba.le) hab
        · exact congrArg (fun u => (u, true)) (Subtype.ext (L.inverse.injective h))
      · intro a
        by_cases h : number a < number (L.inverse a)
        · exact ⟨(⟨a, h⟩, false), rfl⟩
        · have hn : number (L.inverse a) ≠ number a := fun he => L.different a (number.injective he)
          have hb : number (L.inverse a) < number a := lt_of_le_of_ne (le_of_not_gt h) hn
          have ha : number (L.inverse a) < number (L.inverse (L.inverse a)) := by
            rwa [L.involutive a]
          exact ⟨(⟨L.inverse a, ha⟩, true), L.involutive a⟩)

end PairedLabels

namespace CNOTProgram

variable {I J K L : Type} [Fintype K] [Fintype L]

/-- Identify the two sides of every pair with the physical line labels. -/
def linePairPlacement (pair : K × Bool ≃ L) : K × PairWire I J ≃ L × (I ⊕ J) :=
  (Equiv.prodAssoc K Bool (I ⊕ J)).symm.trans (pair.prodCongr (Equiv.refl (I ⊕ J)))

/-- The two parallel batches on all lines, with one physical wire set. -/
noncomputable def lineSchedule (pair : K × Bool ≃ L) (e : Bool × J ↪ I ⊕ J)
    (layers : List (List (CNOT (Wires I J)))) : List (List (CNOT (L × (I ⊕ J)))) :=
  CNOT.embedLayers (linePairPlacement pair).toEmbedding (CNOT.parallelLayers (pairSchedule e layers))

theorem lineSchedule_depth (pair : K × Bool ≃ L) (e : Bool × J ↪ I ⊕ J)
    (layers : List (List (CNOT (Wires I J)))) :
    (lineSchedule pair e layers).length = 2 * layers.length := by
  rw [lineSchedule, CNOT.embedLayers_depth, CNOT.parallelLayers_depth, pairSchedule_depth]

theorem lineSchedule_gateCount (pair : K × Bool ≃ L) (e : Bool × J ↪ I ⊕ J)
    (layers : List (List (CNOT (Wires I J)))) :
    (lineSchedule pair e layers).flatten.length = Fintype.card L * layers.flatten.length := by
  have hc := Fintype.card_congr pair
  rw [Fintype.card_prod, Fintype.card_bool] at hc
  rw [lineSchedule, CNOT.embedLayers_gateCount, CNOT.parallelLayers_gateCount, pairSchedule_gateCount,
    ← mul_assoc, hc]

theorem lineSchedule_valid (pair : K × Bool ≃ L) (e : Bool × J ↪ I ⊕ J)
    {layers : List (List (CNOT (Wires I J)))} (h : CNOT.ValidLayers layers) :
    CNOT.ValidLayers (lineSchedule pair e layers) :=
  CNOT.embedLayers_valid _ (CNOT.parallelLayers_valid (pairSchedule_valid e h))

variable [DecidableEq I] [DecidableEq J] [DecidableEq K] [DecidableEq L]

private theorem run_lineSchedule (pair : K × Bool ≃ L) (e : Bool × J ↪ I ⊕ J)
    (layers : List (List (CNOT (Wires I J)))) (update : Bits (I ⊕ J) → Bits (I ⊕ J))
    (h : ∀ s : Bits (PairWire I J), CNOT.run (pairSchedule e layers).flatten s =
      fun p => update (fun w => s (p.1, w)) p.2) (x : Bits (L × (I ⊕ J))) :
    CNOT.run (lineSchedule pair e layers).flatten x = fun p => update (fun w => x (p.1, w)) p.2 := by
  let place := (linePairPlacement (I := I) (J := J) pair).toEmbedding
  let s := x ∘ place
  funext ⟨l, w⟩
  obtain ⟨⟨k, b⟩, rfl⟩ := pair.surjective l
  change CNOT.run (CNOT.embedLayers place (CNOT.parallelLayers (pairSchedule e layers))).flatten x
    (place (k, b, w)) = update (fun u => x (pair (k, b), u)) w
  rw [CNOT.flatten_embedLayers]
  have he := congrFun (CNOT.run_embed place (CNOT.parallelLayers (pairSchedule e layers)).flatten x)
    (k, b, w)
  have hp := congrFun (CNOT.run_parallelLayers (pairSchedule e layers) s k) (b, w)
  exact he.trans (hp.trans (congrFun (h (s ∘ CNOT.fiberPlacement k)) (b, w)))

variable [Fintype I] [Fintype J]

theorem run_lineSchedule_forward (pair : K × Bool ≃ L) (e : Bool × J ↪ I ⊕ J)
    (p : CNOTProgram I J) (W : Bits I →ₗ[Bit] Bits J) (M : Bits J ≃ₗ[Bit] Bits J)
    (h : ∀ x y w, run p (x, y, w) = (x, y + M.symm (W x), w)) (x : Bits (L × (I ⊕ J))) :
    CNOT.run (lineSchedule pair e p.emit).flatten x =
      fun q => updatedLine W M (fun w => x (q.1, w)) q.2 :=
  run_lineSchedule pair e p.emit (updatedLine W M) (run_pair_emit p e W M h) x

theorem run_lineSchedule_transpose (pair : K × Bool ≃ L) (e : Bool × J ↪ I ⊕ J)
    (p : CNOTProgram I J) (S : Bits I →ₗ[Bit] Bits J)
    (h : ∀ x y w, run p (x, y, w) = (x, y + S x, w)) (x : Bits (L × (I ⊕ J))) :
    CNOT.run (lineSchedule pair e (CNOT.transposeLayers p.emit)).flatten x =
      fun q => updatedLineTranspose S (fun w => x (q.1, w)) q.2 :=
  run_lineSchedule pair e _ (updatedLineTranspose S) (run_pair_transpose_emit p e S h) x

end CNOTProgram

end QLDPCEncoding
