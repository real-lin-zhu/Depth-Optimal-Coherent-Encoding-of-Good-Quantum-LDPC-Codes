import QLDPCEncoding.NativeIndexedEntries

/-!
# Direct access to physical circuit gates

An indexed layer keeps its gate function through placement on line pairs,
local relabelling and circuit transposition. Only the short list of such
layers is built before a gate is requested.
-/

namespace QLDPCEncoding

open CNOTProgram
open OrderedTranslationTerms (enumerate)

namespace IndexedEntries

variable {U V : Type}

def LayersWithin (budget : ℕ → ℕ) (layers : List (IndexedEntries U)) : Prop :=
  ∀ layer ∈ layers, ∀ i, (layer.entry i).work ≤ budget layer.size

theorem LayersWithin.append {K : ℕ → ℕ} {l r : List (IndexedEntries U)}
    (hl : LayersWithin K l) (hr : LayersWithin K r) : LayersWithin K (l ++ r) := by
  intro layer hm i
  rcases List.mem_append.mp hm with h | h
  · exact hl layer h i
  · exact hr layer h i

theorem LayersWithin.weaken {K B : ℕ → ℕ} {layers : List (IndexedEntries U)}
    (h : LayersWithin K layers) (hle : ∀ size, K size ≤ B size) : LayersWithin B layers :=
  fun layer hm i => (h layer hm i).trans (hle _)

theorem LayersWithin.map {K B : ℕ → ℕ} {layers : List (IndexedEntries U)} (h : LayersWithin K layers)
    (f : IndexedEntries U → IndexedEntries V)
    (hf : ∀ a, (∀ i, (a.entry i).work ≤ K a.size) → ∀ i, ((f a).entry i).work ≤ B (f a).size) :
    LayersWithin B (layers.map f) := by
  intro layer hm
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hm
  exact hf a (h a ha)

end IndexedEntries

namespace NativeIndexedCircuit

open IndexedEntries (LayersWithin)
open BinaryWordWork (indexWorkBound indexWorkBound_mono splitProductOrdinalWithWork)
open BinaryWordWork (multiplyNatWithWork_work_le_of_fits)

variable {K L I J U V F : Type} {m : ℕ}

private def embed (e : U ↪ V) (layers : List (IndexedEntries (CNOT U))) :
    List (IndexedEntries (CNOT V)) :=
  layers.map (IndexedEntries.map (CNOT.embed e))

private theorem embed_values (e : U ↪ V) (layers : List (IndexedEntries (CNOT U))) :
    (embed e layers).map IndexedEntries.values = CNOT.embedLayers e (layers.map IndexedEntries.values) := by
  simp only [embed, CNOT.embedLayers, List.map_map, Function.comp_def, IndexedEntries.values_map]

private theorem embed_work {K : ℕ → ℕ} (e : U ↪ V) {layers : List (IndexedEntries (CNOT U))}
    (h : LayersWithin K layers) : LayersWithin K (embed e layers) :=
  h.map _ (fun _ ha i => ha i)

private def copyEntry (order : CountedIndexOrder m F) (layer : IndexedEntries (CNOT U))
    (i : Fin m) (j : Fin layer.size) : Counted (CNOT (F × U)) := do
  let fiber ← order.entry i
  CNOT.embed (CNOT.fiberPlacement fiber) <$> layer.entry j

private def copies (order : CountedIndexOrder m F) (layer : IndexedEntries (CNOT U)) :
    IndexedEntries (CNOT (F × U)) :=
  IndexedEntries.product (copyEntry order layer)

private theorem copies_values (order : CountedIndexOrder m F) (layer : IndexedEntries (CNOT U)) :
    (copies order layer).values =
      (enumerate order.order).flatMap fun p => layer.values.map (CNOT.embed (CNOT.fiberPlacement p)) := by
  rw [copies, IndexedEntries.values_product]
  simp only [copyEntry, Counted.bind_value, Counted.map_value, order.entry_value, List.flatMap_def, enumerate_eq_ofFn, List.map_ofFn,
    IndexedEntries.values, Function.comp_def]

private def parallel (order : CountedIndexOrder m F) (layers : List (IndexedEntries (CNOT U))) :
    List (IndexedEntries (CNOT (F × U))) :=
  layers.map (copies order)

private def parallelWithWork (order : CountedIndexOrder m F) (layers : List (IndexedEntries (CNOT U))) :
    Counted (List (IndexedEntries (CNOT (F × U)))) :=
  Counted.scan layers fun layer =>
    let out := IndexedEntries.productWithWork (copyEntry order layer)
    ⟨out.value, out.work + 8⟩

private theorem parallelWithWork_value (order : CountedIndexOrder m F) (layers : List (IndexedEntries (CNOT U))) :
    (parallelWithWork order layers).value = parallel order layers := by
  simp only [parallelWithWork, Counted.scan_value, IndexedEntries.productWithWork_value, parallel]
  rfl

private theorem parallelWithWork_work_le (order : CountedIndexOrder m F)
    (layers : List (IndexedEntries (CNOT U))) {w : ℕ}
    (hm : m < 2 ^ w) (hSize : ∀ layer ∈ layers, layer.size < 2 ^ w) :
    (parallelWithWork order layers).work ≤ layers.length * (120 * (w + 1) ^ 2 + 12) := by
  apply Counted.scan_work_le
  intro layer hl
  change (IndexedEntries.productWithWork (copyEntry order layer)).work + 8 ≤ _
  rw [IndexedEntries.productWithWork_work]
  exact Nat.add_le_add_right (Nat.add_le_add_right (multiplyNatWithWork_work_le_of_fits hm (hSize layer hl)) _) _

private theorem parallel_values (order : CountedIndexOrder m F) (layers : List (IndexedEntries (CNOT U))) :
    (parallel order layers).map IndexedEntries.values =
      OrderedLineCircuit.parallelLayers order.order (layers.map IndexedEntries.values) := by
  simp only [parallel, OrderedLineCircuit.parallelLayers, List.map_map, Function.comp_def]
  apply List.map_congr_left
  intro layer _
  exact copies_values order layer

private theorem parallel_work {K : ℕ → ℕ} (order : CountedIndexOrder m F) {layers : List (IndexedEntries (CNOT U))}
    (hK : Monotone K) (h : LayersWithin K layers) (E : ℕ) (he : ∀ i, (order.entry i).work ≤ E) :
    LayersWithin (fun size => indexWorkBound size + (E + K size)) (parallel order layers) := by
  apply h.map _
  intro layer hLayer i
  let p : Fin m × Fin layer.size := (splitProductOrdinalWithWork i).value
  have hp : 0 < m := (Nat.zero_le p.1.val).trans_lt p.1.isLt
  have hSize : layer.size ≤ m * layer.size := Nat.le_mul_of_pos_left _ hp
  apply IndexedEntries.product_entry_work_le
  intro a b
  exact Nat.add_le_add (he a) ((hLayer b).trans (hK hSize))

private def bankLayers (banks : Bool × J ↪ I ⊕ J)
    (layers : List (IndexedEntries (CNOT (Wires I J)))) :
    List (IndexedEntries (CNOT (Bool × (I ⊕ J)))) :=
  embed (pairPlacement banks false) layers ++ embed (pairPlacement banks true) layers

def lines (order : Fin m ≃ K) (pair : K × Bool ≃ L) (banks : Bool × J ↪ I ⊕ J)
    (layers : List (IndexedEntries (CNOT (Wires I J)))) : List (IndexedEntries (CNOT (L × (I ⊕ J)))) :=
  embed (linePairPlacement pair).toEmbedding
    (parallel (CountedIndexOrder.ofEquiv order) (bankLayers banks layers))

private def linesWithWork (order : Fin m ≃ K) (pair : K × Bool ≃ L) (banks : Bool × J ↪ I ⊕ J)
    (layers : List (IndexedEntries (CNOT (Wires I J)))) :
    Counted (List (IndexedEntries (CNOT (L × (I ⊕ J))))) :=
  let out := parallelWithWork (CountedIndexOrder.ofEquiv order) (bankLayers banks layers)
  ⟨embed (linePairPlacement pair).toEmbedding out.value, out.work + 16 * (layers.length + 1)⟩

private theorem linesWithWork_value (order : Fin m ≃ K) (pair : K × Bool ≃ L) (banks : Bool × J ↪ I ⊕ J)
    (layers : List (IndexedEntries (CNOT (Wires I J)))) :
    (linesWithWork order pair banks layers).value = lines order pair banks layers := by
  simp only [linesWithWork, parallelWithWork_value, lines]

private theorem linesWithWork_work_le (order : Fin m ≃ K) (pair : K × Bool ≃ L) (banks : Bool × J ↪ I ⊕ J)
    (layers : List (IndexedEntries (CNOT (Wires I J)))) {w : ℕ}
    (hm : m < 2 ^ w) (hs : ∀ layer ∈ layers, layer.size < 2 ^ w) :
    (linesWithWork order pair banks layers).work ≤ layers.length * (240 * (w + 1) ^ 2 + 40) + 16 := by
  have hbank : ∀ layer ∈ bankLayers banks layers, layer.size < 2 ^ w := by
    intro layer hl
    simp only [bankLayers, embed, List.mem_append, List.mem_map] at hl
    rcases hl with ⟨src, hsrc, rfl⟩ | ⟨src, hsrc, rfl⟩ <;> exact hs src hsrc
  have hw := parallelWithWork_work_le (CountedIndexOrder.ofEquiv order) (bankLayers banks layers) hm hbank
  simp only [bankLayers, embed, List.length_append, List.length_map] at hw
  calc
    _ ≤ (layers.length + layers.length) * (120 * (w + 1) ^ 2 + 12) + 16 * (layers.length + 1) :=
      Nat.add_le_add_right hw _
    _ = _ := by ring

theorem lines_values (order : Fin m ≃ K) (pair : K × Bool ≃ L) (banks : Bool × J ↪ I ⊕ J)
    (layers : List (IndexedEntries (CNOT (Wires I J)))) :
    (lines order pair banks layers).map IndexedEntries.values =
      OrderedLineCircuit.emitLines order pair banks (layers.map IndexedEntries.values) := by
  simp only [lines, bankLayers, embed_values, parallel_values, CountedIndexOrder.ofEquiv, List.map_append,
    pairSchedule, OrderedLineCircuit.emitLines]

theorem lines_work {B : ℕ → ℕ} (order : Fin m ≃ K) (pair : K × Bool ≃ L) (banks : Bool × J ↪ I ⊕ J)
    {layers : List (IndexedEntries (CNOT (Wires I J)))} (hB : Monotone B) (h : LayersWithin B layers) :
    LayersWithin (fun size => indexWorkBound size + B size) (lines order pair banks layers) := by
  exact (embed_work _ (parallel_work (CountedIndexOrder.ofEquiv order) hB
    ((embed_work _ h).append (embed_work _ h)) 0 (fun _ => Nat.le_refl _))).weaken
      (fun s => by simp only [Nat.zero_add, le_refl])

private def transpose (layers : List (IndexedEntries (CNOT U))) : List (IndexedEntries (CNOT U)) :=
  layers.reverse.map (fun layer => layer.reverse.map CNOT.exchange)

private theorem transpose_values (layers : List (IndexedEntries (CNOT U))) :
    (transpose layers).map IndexedEntries.values = CNOT.transposeLayers (layers.map IndexedEntries.values) := by
  simp only [transpose, List.map_map, Function.comp_def, IndexedEntries.values_map,
    IndexedEntries.values_reverse, CNOT.transposeLayers, List.map_reverse]

private theorem transpose_work {K : ℕ → ℕ} {layers : List (IndexedEntries (CNOT U))}
    (h : LayersWithin K layers) :
    LayersWithin (fun size => indexWorkBound size + K size) (transpose layers) := by
  intro layer hm j
  obtain ⟨src, hs, rfl⟩ := List.mem_map.mp hm
  exact IndexedEntries.reverse_entry_work_le src _ (h src (List.mem_reverse.mp hs)) j

private def localGates (order : CountedIndexOrder m F) (place : F × U ↪ V) (gates : List (CNOT U)) :
    List (IndexedEntries (CNOT V)) :=
  embed place (parallel order (gates.map (fun g => IndexedEntries.ofList [g])))

private def localGatesWithWork (order : CountedIndexOrder m F) (place : F × U ↪ V) (gates : List (CNOT U)) :
    Counted (List (IndexedEntries (CNOT V))) :=
  let out := parallelWithWork order (gates.map (fun g => IndexedEntries.ofList [g]))
  ⟨embed place out.value, out.work + 16 * (gates.length + 1)⟩

private theorem localGatesWithWork_value (order : CountedIndexOrder m F) (place : F × U ↪ V) (gates : List (CNOT U)) :
    (localGatesWithWork order place gates).value = localGates order place gates := by
  simp only [localGatesWithWork, parallelWithWork_value, localGates]

private theorem localGatesWithWork_work_le (order : CountedIndexOrder m F) (place : F × U ↪ V)
    (gates : List (CNOT U)) {w : ℕ} (hm : m < 2 ^ w) (hone : 1 < 2 ^ w) :
    (localGatesWithWork order place gates).work ≤ gates.length * (240 * (w + 1) ^ 2 + 40) + 16 := by
  let sources := gates.map fun g => IndexedEntries.ofList [g]
  have hs : ∀ layer ∈ sources, layer.size < 2 ^ w := by
    intro layer hl
    obtain ⟨g, _, rfl⟩ := List.mem_map.mp hl
    exact hone
  have hw := parallelWithWork_work_le order sources hm hs
  simp only [sources, List.length_map] at hw
  calc
    _ ≤ gates.length * (120 * (w + 1) ^ 2 + 12) + 16 * (gates.length + 1) :=
      Nat.add_le_add_right hw _
    _ = gates.length * (120 * (w + 1) ^ 2 + 28) + 16 := by ring
    _ ≤ _ := Nat.add_le_add_right (Nat.mul_le_mul_left _ (by omega)) _

private theorem localGates_values (order : CountedIndexOrder m F) (place : F × U ↪ V) (gates : List (CNOT U)) :
    (localGates order place gates).map IndexedEntries.values = OrderedNativeEncoder.emitLocal order.order place gates := by
  simp only [localGates, embed_values, parallel_values, List.map_map, Function.comp_def,
    IndexedEntries.values_ofList, OrderedNativeEncoder.emitLocal]

private theorem localGates_work (order : CountedIndexOrder m F) (place : F × U ↪ V)
    (gates : List (CNOT U)) (E : ℕ) (he : ∀ i, (order.entry i).work ≤ E) :
    LayersWithin (fun size => indexWorkBound size + (E + 4)) (localGates order place gates) := by
  have h : LayersWithin (fun _ => 4) (gates.map fun g => IndexedEntries.ofList [g]) := by
    intro layer hm i
    obtain ⟨g, _, rfl⟩ := List.mem_map.mp hm
    exact IndexedEntries.ofList_entry_work_le [g] i
  exact embed_work _ (parallel_work order (fun _ _ _ => Nat.le_refl _) h E he)

section Layout

open OrderedNativeShear.Layout OrderedNativeEncoder

variable {A B C D X P Q : Type} {nA nB p q : ℕ}
  [Fintype A] [Fintype B] [Fintype C] [Fintype D] [DecidableEq A] [DecidableEq B]
  (left : NativePivotLayout A C) (right : NativePivotLayout B D)
  (leftFibers : CountedIndexOrder nA (B × X)) (rightFibers : CountedIndexOrder nB (A × X))
  (rowOrder : Fin p ≃ P) (rowPair : P × Bool ≃ B)
  (colOrder : Fin q ≃ Q) (colPair : Q × Bool ≃ A)
  (leftInverse : List (IndexedEntries (CNOT (Wires (↥left.inputLabels × X) (C × X)))))
  (rightInverse : List (IndexedEntries (CNOT (Wires (↥right.inputLabels × X) (D × X)))))
  (leftLocal : List (CNOT A)) (rightLocal : List (CNOT B))

def layers : List (IndexedEntries (CNOT (Face A B X))) :=
  transpose (embed (placeLeft left X) (lines rowOrder rowPair (workspace left X) leftInverse)) ++
    (transpose (localGates leftFibers (Equiv.prodComm (B × X) A).toEmbedding leftLocal) ++
      (embed (placeRight right X) (lines colOrder colPair (workspace right X) rightInverse) ++
        localGates rightFibers (rightLocalPlace X).toEmbedding rightLocal))

/-- Place the inverse and local blocks, computing each replicated layer size. -/
def layersWithWork : Counted (List (IndexedEntries (CNOT (Face A B X)))) :=
  let li := linesWithWork rowOrder rowPair (workspace left X) leftInverse
  let ll := localGatesWithWork leftFibers (Equiv.prodComm (B × X) A).toEmbedding leftLocal
  let ri := linesWithWork colOrder colPair (workspace right X) rightInverse
  let rl := localGatesWithWork rightFibers (rightLocalPlace X).toEmbedding rightLocal
  ⟨transpose (embed (placeLeft left X) li.value) ++
      (transpose ll.value ++ (embed (placeRight right X) ri.value ++ rl.value)),
    li.work + ll.work + ri.work + rl.work +
      24 * (leftInverse.length + rightInverse.length + leftLocal.length + rightLocal.length + 1)⟩

theorem layersWithWork_value :
    (layersWithWork left right leftFibers rightFibers rowOrder rowPair colOrder colPair leftInverse rightInverse
      leftLocal rightLocal).value =
        layers left right leftFibers rightFibers rowOrder rowPair colOrder colPair leftInverse rightInverse
          leftLocal rightLocal := by
  simp only [layersWithWork, layers, linesWithWork_value, localGatesWithWork_value]

theorem layersWithWork_work_le {w : ℕ} (hp : p < 2 ^ w) (hq : q < 2 ^ w)
    (ha : nA < 2 ^ w) (hb : nB < 2 ^ w) (hone : 1 < 2 ^ w)
    (hl : ∀ l ∈ leftInverse, l.size < 2 ^ w) (hr : ∀ l ∈ rightInverse, l.size < 2 ^ w) :
    (layersWithWork left right leftFibers rightFibers rowOrder rowPair colOrder colPair leftInverse rightInverse
      leftLocal rightLocal).work ≤
      (leftInverse.length + rightInverse.length + leftLocal.length + rightLocal.length + 1) *
        (240 * (w + 1) ^ 2 + 88) := by
  let N := leftInverse.length + rightInverse.length + leftLocal.length + rightLocal.length
  let K := 240 * (w + 1) ^ 2 + 40
  have hLi := linesWithWork_work_le rowOrder rowPair (workspace left X) leftInverse hp hl
  have hLl := localGatesWithWork_work_le leftFibers (Equiv.prodComm (B × X) A).toEmbedding leftLocal ha hone
  have hRi := linesWithWork_work_le colOrder colPair (workspace right X) rightInverse hq hr
  have hRl := localGatesWithWork_work_le rightFibers (rightLocalPlace X).toEmbedding rightLocal hb hone
  calc
    _ ≤ (leftInverse.length * K + 16) + (leftLocal.length * K + 16) +
        (rightInverse.length * K + 16) + (rightLocal.length * K + 16) + 24 * (N + 1) :=
      Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add hLi hLl) hRi) hRl) _
    _ = N * (K + 24) + 88 := by dsimp only [N]; ring
    _ ≤ N * (240 * (w + 1) ^ 2 + 88) + (240 * (w + 1) ^ 2 + 88) :=
      Nat.add_le_add (Nat.mul_le_mul_left _ (by dsimp only [K]; omega)) (Nat.le_add_left _ _)
    _ = _ := by simp only [N, Nat.add_mul, Nat.one_mul]

theorem layers_values :
    (layers left right leftFibers rightFibers rowOrder rowPair colOrder colPair leftInverse rightInverse
      leftLocal rightLocal).map IndexedEntries.values =
      emitCNOTsFromLayout left right leftFibers.order rightFibers.order rowOrder rowPair colOrder colPair
        (leftInverse.map IndexedEntries.values) (rightInverse.map IndexedEntries.values) leftLocal rightLocal := by
  simp only [layers, List.map_append, transpose_values, localGates_values, embed_values, lines_values,
    emitCNOTsFromLayout, emitLeft, emitRight]

theorem layers_work (K E F : ℕ)
    (hl : LayersWithin (fun size => E + 2 * K + indexWorkBound size) leftInverse)
    (hr : LayersWithin (fun size => E + 2 * K + indexWorkBound size) rightInverse)
    (hL : ∀ i, (leftFibers.entry i).work ≤ F) (hR : ∀ i, (rightFibers.entry i).work ≤ F) :
    LayersWithin (fun size => E + 2 * K + F + 4 + 3 * indexWorkBound size)
      (layers left right leftFibers rightFibers rowOrder rowPair colOrder colPair
        leftInverse rightInverse leftLocal rightLocal) := by
  have hMono : Monotone (fun size => E + 2 * K + indexWorkBound size) :=
    fun _ _ h => Nat.add_le_add_left (indexWorkBound_mono h) _
  have hli := transpose_work (embed_work (placeLeft left X)
    (lines_work rowOrder rowPair (workspace left X) hMono hl))
  have hll := transpose_work (localGates_work leftFibers (Equiv.prodComm (B × X) A).toEmbedding leftLocal F hL)
  have hri := embed_work (placeRight right X) (lines_work colOrder colPair (workspace right X) hMono hr)
  have hrl := localGates_work rightFibers (rightLocalPlace X).toEmbedding rightLocal F hR
  exact (hli.weaken (fun _ => by omega)).append
    ((hll.weaken (fun _ => by omega)).append
      ((hri.weaken (fun _ => by omega)).append (hrl.weaken (fun _ => by omega))))

end Layout

section Hadamards

variable {A B C D X : Type} {a b n : ℕ}
  [Fintype C] [Fintype D] [DecidableEq A] [DecidableEq B]
  (left : NativePivotLayout A C) (right : NativePivotLayout B D)

private def hadamardLabel (p : A × B) : Bool :=
  decide ((p.1 ∈ left.pivotLabels false ∧ p.2 ∉ right.pivotLabels false) ∨
    (p.1 ∈ left.pivotLabels true ∧ p.2 ∉ right.pivotLabels true))

private theorem product_flatMap {S T : Type} (xs : List S) (ys : List T) :
    xs ×ˢ ys = xs.flatMap fun x => ys.map (fun y => (x, y)) := by
  induction xs <;> simp [*]

omit [DecidableEq A] [DecidableEq B] in
private theorem filter_fibers (xs : List A) (ys : List B) (zs : List X) (keep : A × B → Bool) :
    (xs ×ˢ (ys ×ˢ zs)).filter (fun p => keep (p.1, p.2.1)) =
      ((xs ×ˢ ys).filter keep).flatMap (fun p => zs.map (fun x => (p.1, p.2, x))) := by
  have hp : (xs ×ˢ (ys ×ˢ zs)) = (xs ×ˢ ys).flatMap
      (fun p => zs.map (fun x => (p.1, p.2, x))) := by
    simp only [product_flatMap, List.map_flatMap, List.map_map, List.flatMap_assoc, List.flatMap_map,
      Function.comp_def]
  rw [hp, List.filter_flatMap]
  generalize xs ×ˢ ys = pairs
  induction pairs with
  | nil => rfl
  | cons p rest ih =>
    rw [List.flatMap_cons, ih]
    cases he : keep p <;>
      simp [List.filter_map, Function.comp_def, he]

private def hadamardPairs (leftOrder : Fin a ≃ A) (rightOrder : Fin b ≃ B) : List (A × B) :=
  (enumerate leftOrder ×ˢ enumerate rightOrder).filter (hadamardLabel left right)

private theorem hadamardPairs_length_le (leftOrder : Fin a ≃ A) (rightOrder : Fin b ≃ B) :
    (hadamardPairs left right leftOrder rightOrder).length ≤ a * b := by
  simpa only [hadamardPairs, List.length_product, enumerate, List.length_map, List.length_finRange] using
    List.length_filter_le (hadamardLabel left right) (enumerate leftOrder ×ˢ enumerate rightOrder)

private def hadamardEntry (pairs : List (A × B)) (addressOrder : CountedIndexOrder n X)
    (i : Fin pairs.length) (j : Fin n) : Counted (Face A B X) := do
  let p ← (IndexedEntries.ofList pairs).entry i
  let x ← addressOrder.entry j
  pure (p.1, p.2, x)

def hadamards (leftOrder : Fin a ≃ A) (rightOrder : Fin b ≃ B) (addressOrder : CountedIndexOrder n X) :
    IndexedEntries (Face A B X) :=
  IndexedEntries.product (hadamardEntry (hadamardPairs left right leftOrder rightOrder) addressOrder)

def hadamardsWithWork (leftOrder : Fin a ≃ A) (rightOrder : Fin b ≃ B) (addressOrder : CountedIndexOrder n X) :
    Counted (IndexedEntries (Face A B X)) :=
  IndexedEntries.productWithWork (hadamardEntry (hadamardPairs left right leftOrder rightOrder) addressOrder)

theorem hadamardsWithWork_value (leftOrder : Fin a ≃ A) (rightOrder : Fin b ≃ B)
    (addressOrder : CountedIndexOrder n X) :
    (hadamardsWithWork left right leftOrder rightOrder addressOrder).value =
      hadamards left right leftOrder rightOrder addressOrder :=
  IndexedEntries.productWithWork_value _

theorem hadamardsWithWork_work_le (leftOrder : Fin a ≃ A) (rightOrder : Fin b ≃ B)
    (addressOrder : CountedIndexOrder n X) {w : ℕ} (hab : a * b < 2 ^ w) (hn : n < 2 ^ w) :
    (hadamardsWithWork left right leftOrder rightOrder addressOrder).work ≤ 120 * (w + 1) ^ 2 + 4 := by
  rw [hadamardsWithWork, IndexedEntries.productWithWork_work]
  exact Nat.add_le_add_right
    (multiplyNatWithWork_work_le_of_fits ((hadamardPairs_length_le left right leftOrder rightOrder).trans_lt hab) hn) _

theorem hadamards_values (leftOrder : Fin a ≃ A) (rightOrder : Fin b ≃ B) (addressOrder : CountedIndexOrder n X) :
    (hadamards left right leftOrder rightOrder addressOrder).values =
      OrderedNativeEncoder.emitHadamardsFromLayout left right leftOrder rightOrder addressOrder.order := by
  let pairs := (enumerate leftOrder ×ˢ enumerate rightOrder).filter (hadamardLabel left right)
  change (IndexedEntries.product fun (i : Fin pairs.length) (j : Fin n) => do
    let p ← (IndexedEntries.ofList pairs).entry i
    let x ← addressOrder.entry j
    (pure (p.1, p.2, x) : Counted (Face A B X))).values = _
  rw [IndexedEntries.values_product]
  have hm (i : Fin pairs.length) :
      (List.ofFn fun j : Fin n => (pairs[i.val].1, pairs[i.val].2, addressOrder.order j)) =
        (enumerate addressOrder.order).map (fun x => (pairs[i.val].1, pairs[i.val].2, x)) := by
    simp only [enumerate_eq_ofFn, List.map_ofFn, Function.comp_def]
  simp only [Counted.bind_value, Counted.pure_value, IndexedEntries.ofList_entry_value, addressOrder.entry_value, hm]
  let fiber (p : A × B) := (enumerate addressOrder.order).map (fun x => (p.1, p.2, x))
  have hlist := congrArg List.flatten (List.ofFn_getElem_eq_map pairs fiber)
  exact hlist.trans ((filter_fibers (enumerate leftOrder) (enumerate rightOrder) (enumerate addressOrder.order)
    (hadamardLabel left right)).symm)

theorem hadamards_entry_work_le (leftOrder : Fin a ≃ A) (rightOrder : Fin b ≃ B)
    (addressOrder : CountedIndexOrder n X) (E : ℕ) (he : ∀ i, (addressOrder.entry i).work ≤ E)
    (i : Fin (hadamards left right leftOrder rightOrder addressOrder).size) :
    ((hadamards left right leftOrder rightOrder addressOrder).entry i).work ≤
      indexWorkBound (a * b * n) + (2 * (a * b + 1) + E) := by
  let pairs := (enumerate leftOrder ×ˢ enumerate rightOrder).filter (hadamardLabel left right)
  have hPairs : pairs.length ≤ a * b := hadamardPairs_length_le left right leftOrder rightOrder
  let entry (p : Fin pairs.length) (x : Fin n) : Counted (Face A B X) := do
    let pair ← (IndexedEntries.ofList pairs).entry p
    let address ← addressOrder.entry x
    pure (pair.1, pair.2, address)
  have hw : ((hadamards left right leftOrder rightOrder addressOrder).entry i).work ≤
      indexWorkBound (pairs.length * n) + (2 * (a * b + 1) + E) := by
    change ((IndexedEntries.product entry).entry i).work ≤ _
    apply IndexedEntries.product_entry_work_le
    intro p x
    simp only [entry, Counted.bind_work, Counted.pure_work, Nat.add_zero]
    exact Nat.add_le_add ((IndexedEntries.ofList_entry_work_le pairs p).trans
      (Nat.mul_le_mul_left _ (Nat.add_le_add_right hPairs 1))) (he x)
  exact hw.trans (Nat.add_le_add_right (indexWorkBound_mono (Nat.mul_le_mul_right n hPairs)) _)

end Hadamards

end NativeIndexedCircuit

end QLDPCEncoding
