import QLDPCEncoding.CongruenceAddressComparisonWork
import QLDPCEncoding.CongruenceBinaryAddressWork
import QLDPCEncoding.CongruenceCompilerSizes
import QLDPCEncoding.CongruenceGeneratorCompilationWork
import QLDPCEncoding.CongruencePeriodWork
import QLDPCEncoding.NativeIndexedCircuit
import QLDPCEncoding.NativeSparseDescriptorWork

/-!
# Direct incidence and gate queries for the congruence compiler

The indexed compiler stores the check-row readers, Hadamard reader and
short list of CNOT layer descriptors. Each reader selects the required
packed address directly. Materializing the readers gives the reference
output in exactly its original order.
-/

namespace QLDPCEncoding.CongruenceSeed.SLThreeAddress

open BinaryKernelElimination PackedArithmetic CNOTProgram
open BinaryWordWork (indexWorkBound indexWorkBound_mono indexWorkConstant indexWorkBound_block)
open BinaryWordWork (ordinalReadWork ordinalReadWork_width_le ordinalWidthWithWork ordinalWidthWithWork_le_scaledPow)
open BinaryWordWork (multiplyNatWithWork multiplyNatWithWork_value multiplyNatWithWork_work_le_of_fits)

structure CompilationEntries (A X : Type) (r e f : ℕ) where
  xChecks : IndexedEntries ((Bool × Face (Fin r) (Fin f) X) × List (Face A A X))
  zChecks : IndexedEntries ((Bool × Face (Fin e) (Fin r) X) × List (Face A A X))
  hadamards : IndexedEntries (Face A A X)
  cnots : List (IndexedEntries (CNOT (Face A A X)))

namespace CompilationEntries

variable {A X : Type} {r e f : ℕ}

def materialize (out : CompilationEntries A X r e f) : CompilationOutput A X r e f :=
  ⟨out.xChecks.values, out.zChecks.values, out.hadamards.values, out.cnots.map IndexedEntries.values⟩

def readIncidence {I P : Type} (rows : IndexedEntries (I × List P)) (row slot : ℕ) : Counted (Option P) := do
  let record ← rows.read row
  match record with
  | none => pure none
  | some item => IndexedEntries.readList item.2 slot

theorem readIncidence_value {I P : Type} (rows : IndexedEntries (I × List P)) (row slot : ℕ) :
    (readIncidence rows row slot).value = (rows.values[row]?).bind (fun item => item.2[slot]?) := by
  simp only [readIncidence, Counted.bind_value, IndexedEntries.read_value]
  cases rows.values[row]? <;> simp [IndexedEntries.readList_value]

theorem readIncidence_work_le {I P : Type} (rows : IndexedEntries (I × List P)) (row slot K s : ℕ)
    (h : ∀ i, (rows.entry i).work ≤ K) (hs : ∀ item ∈ rows.values, item.2.length ≤ s) :
    (readIncidence rows row slot).work ≤ K + 2 * (s + 1) := by
  simp only [readIncidence, Counted.bind_work, IndexedEntries.read_value]
  apply Nat.add_le_add (IndexedEntries.read_work_le rows K h row)
  split
  · exact Nat.zero_le _
  · rename_i record hr
    exact (IndexedEntries.readList_work_le record.2 slot).trans
      (Nat.mul_le_mul_left _ (Nat.add_le_add_right (hs record (List.mem_of_getElem? hr)) _))

def readCNOT (out : CompilationEntries A X r e f) (layer gate : ℕ) :
    Counted (Option (CNOT (Face A A X))) :=
  IndexedEntries.readLayer out.cnots layer gate

theorem readCNOT_value (out : CompilationEntries A X r e f) (layer gate : ℕ) :
    (out.readCNOT layer gate).value = (out.materialize.gates.2[layer]?).bind (fun l => l[gate]?) :=
  IndexedEntries.readLayer_value out.cnots layer gate

private theorem readCNOT_index_work_le (out : CompilationEntries A X r e f) (layer gate B : ℕ)
    (h : IndexedEntries.LayersWithin (fun size => B + 3 * indexWorkBound size) out.cnots) :
    (out.readCNOT layer gate).work ≤ 2 * (out.cnots.length + 1) +
      (B + 3 * indexWorkBound out.materialize.gates.2.flatten.length) := by
  apply IndexedEntries.readLayer_work_le
  intro item hmem i
  have hp : item.values ∈ out.cnots.map IndexedEntries.values := List.mem_map.mpr ⟨item, hmem, rfl⟩
  have hsize : item.size ≤ out.materialize.gates.2.flatten.length := calc
    _ = item.values.length := (IndexedEntries.values_length item).symm
    _ ≤ _ := (List.sublist_flatten_of_mem hp).length_le
  exact (h item hmem i).trans
    (Nat.add_le_add_left (Nat.mul_le_mul_left _ (indexWorkBound_mono hsize)) _)

private theorem cnot_resources_le (out : CompilationEntries A X r e f) (ref : CompilationOutput A X r e f)
    (h : out.materialize = ref) (n L D C : ℕ) (hDepth : 1 + ref.gates.2.length ≤ D * L)
    (hSize : ref.gates.1.length + ref.gates.2.flatten.length ≤ C * n * L) :
    out.cnots.length + 1 ≤ D * L ∧ out.materialize.gates.2.flatten.length ≤ (C + 1) * n * L := by
  constructor
  · have hLayerCount : out.cnots.length = ref.gates.2.length := by
      rw [← h]
      simp only [materialize, List.length_map]
    rw [hLayerCount, Nat.add_comm]
    exact hDepth
  · rw [h]
    exact (Nat.le_add_left _ _).trans (hSize.trans
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.le_succ _))))

end CompilationEntries

private def indexedCheckRows {A B C D X : Type} {a b : ℕ}
    (mul : X → X → Counted X) (genL : A → X) (genR : B → X) (flipL : A → A) (flipR : B → B)
    (as : Fin a ≃ A) (bs : Fin b ≃ B) (index : IndexedEntries (Bool × Face C D X))
    (side : Bool → Bool × Bool) (u : C → Bits A) (v : D → Bits B) :
    IndexedEntries ((Bool × Face C D X) × List (Face A B X)) :=
  ⟨index.size, fun i => index.entry i >>= OrderedNativeChecks.rowWithTraversalWork mul genL genR flipL flipR as bs side u v⟩

private theorem indexedCheckRows_values {A B C D X : Type} {a b m : ℕ}
    (mul : X → X → Counted X) (genL : A → X) (genR : B → X) (flipL : A → A) (flipR : B → B)
    (as : Fin a ≃ A) (bs : Fin b ≃ B) (order : Fin m ≃ Bool × Face C D X)
    (index : Fin m → Counted (Bool × Face C D X)) (hindex : ∀ i, (index i).value = order i)
    (side : Bool → Bool × Bool) (u : C → Bits A) (v : D → Bits B) :
    (indexedCheckRows mul genL genR flipL flipR as bs ⟨m, index⟩ side u v).values =
      OrderedNativeChecks.emitRows (fun x y => (mul x y).value) genL genR flipL flipR as bs order side u v := by
  rw [← OrderedNativeChecks.indexedRows_values mul genL genR flipL flipR as bs order side u v]
  simp only [indexedCheckRows, OrderedNativeChecks.indexedRows, IndexedEntries.values,
    Counted.bind_value, hindex, OrderedNativeChecks.rowWithTraversalWork_value, OrderedNativeChecks.rowWithWork_value]

private theorem indexedIncidence_work_le {A B C D X : Type} {a b m : ℕ}
    (mul : X → X → Counted X) (genL : A → X) (genR : B → X) (flipL : A → A) (flipR : B → B)
    (as : Fin a ≃ A) (bs : Fin b ≃ B) (order : Fin m ≃ Bool × Face C D X)
    (index : Fin m → Counted (Bool × Face C D X)) (hindex : ∀ i, (index i).value = order i)
    (side : Bool → Bool × Bool) (u : C → Bits A) (v : D → Bits B)
    (row slot K I : ℕ) (hm : ∀ x y, (mul x y).work ≤ K) (hi : ∀ i, (index i).work ≤ I) :
    (CompilationEntries.readIncidence
      (indexedCheckRows mul genL genR flipL flipR as bs ⟨m, index⟩ side u v) row slot).work ≤
      I + (a * b * (2 * K) + OrderedNativeChecks.rowTraversalWork a b) + 2 * (a * b + 1) := by
  apply CompilationEntries.readIncidence_work_le
  · intro i
    exact Nat.add_le_add (hi i)
      (OrderedNativeChecks.rowWithTraversalWork_work_le mul genL genR flipL flipR as bs K hm side u v (index i).value)
  · rw [indexedCheckRows_values mul genL genR flipL flipR as bs order index hindex]
    rintro ⟨i, s⟩ hs
    change s.length ≤ a * b
    rw [(OrderedNativeChecks.mem_emitRows (fun x y => (mul x y).value) genL genR flipL flipR as bs
      order side u v i s).mp hs]
    simpa only [OrderedNativeChecks.rowSupport, enumerate_eq_ofFn, List.length_ofFn] using
      NativeCheckEmission.length_support_le (fun x y => (mul x y).value) genL genR flipL flipR
        (OrderedTranslationTerms.enumerate as) (OrderedTranslationTerms.enumerate bs) (side i.1).1
        (side i.1).2 i.2.2.2 (u i.2.1) (v i.2.2.1)

variable {k₀ k₁ m r e f : ℕ} (fixed : FixedFamilyData k₀ k₁ m r e f)

open OrderedNativeChecks NativeEncoderCompilation

/-- Defer the reference inverse until an inverse position is requested. -/
@[noinline] private def packedOrdinalInverse (k t : ℕ) (x : ExtensionAddress k t) :
    Fin (2 ^ (k + 8 * t)) :=
  (extensionOrdinal k t).symm x

private def packedAddressOrder (k t : ℕ) :
    CountedIndexOrder (2 ^ (k + 8 * t)) (ExtensionAddress k t) where
  order :=
    { toFun := fun i => (extensionOrdinalWithWork i).value
      invFun := packedOrdinalInverse k t
      left_inv := fun i => by
        change (extensionOrdinal k t).symm (extensionOrdinalWithWork i).value = i
        rw [extensionOrdinalWithWork_value, Equiv.symm_apply_apply]
      right_inv := fun x => by
        change (extensionOrdinalWithWork ((extensionOrdinal k t).symm x)).value = x
        rw [extensionOrdinalWithWork_value, Equiv.apply_symm_apply] }
  entry := extensionOrdinalWithWork
  entry_value _ := rfl

private theorem packedAddressOrder_order (k t : ℕ) :
    (packedAddressOrder k t).order = extensionOrdinal k t :=
  Equiv.ext extensionOrdinalWithWork_value

private def indexOrderOfSize {A : Type} {n : ℕ} (order : CountedIndexOrder n A)
    (size : ℕ) (spec : size = n) : CountedIndexOrder size A where
  order :=
    { toFun := fun i => order.order (i.cast spec)
      invFun := fun x => (order.order.symm x).cast spec.symm
      left_inv := fun i => by
        subst size
        simpa only [Fin.cast_refl, id_eq] using order.order.symm_apply_apply i
      right_inv := fun x => by
        subst size
        simpa only [Fin.cast_refl, id_eq] using order.order.apply_symm_apply x }
  entry i := order.entry (i.cast spec)
  entry_value i := order.entry_value (i.cast spec)

private theorem indexOrderOfSize_self {A : Type} {n : ℕ} (order : CountedIndexOrder n A) :
    indexOrderOfSize order n rfl = order := by
  rcases order with ⟨⟨_, _, _, _⟩, _, _⟩
  rfl

private def assembleIndexed (t : ℕ) (table : State (fixed.seedCount * 2 ^ (8 * t)))
    (mul : ExtensionAddress table.size t → ExtensionAddress table.size t → Counted (ExtensionAddress table.size t))
    (inv : ExtensionAddress table.size t → Counted (ExtensionAddress table.size t))
    (gen : NativeLabel k₀ k₁ m → ExtensionAddress table.size t)
    (g : ℕ) (gEq : g = 2 ^ (table.size + 8 * t))
    (fiberSize : ℕ) (fiberEq : fiberSize = 2 * fixed.pairCount * g)
    (xSizes : CheckRowSizes r f g) (zSizes : CheckRowSizes e r g) :
    Counted (CompilationEntries (NativeLabel k₀ k₁ m) (ExtensionAddress table.size t) r e f) :=
  let addresses := indexOrderOfSize (packedAddressOrder table.size t) g gEq
  let labels := fixed.labelOrder
  let flip := fun p : NativeLabel k₀ k₁ m => (!p.1, p.2)
  let rowOrder := Equiv.refl (Fin r)
  let fibers := indexOrderOfSize ((CountedIndexOrder.ofEquiv labels).product addresses) fiberSize fiberEq
  let pair := Equiv.prodComm (NativePair k₀ k₁ m) Bool
  let period := familyPeriodWithWork t r
  let lookupWork := table.size + 8 * t + 1
  let rev := Counted.cacheOfFnWithWork labels (fun a => inv (gen a))
  let left := indexedLocalInverseWithWork addressEquality lookupWork fixed.left.localData
    (fixed.left.listing labels rowOrder gen)
    addresses mul inv false period.value
  let right := indexedLocalInverseWithWork addressEquality lookupWork fixed.right.localData
    (fixed.right.listing labels rowOrder rev.value)
    addresses mul inv true period.value
  let hadamards := NativeIndexedCircuit.hadamardsWithWork fixed.left.localData.layout fixed.right.localData.layout
    labels labels addresses
  let cnots := NativeIndexedCircuit.layersWithWork fixed.left.localData.layout fixed.right.localData.layout fibers fibers
    fixed.pairOrder pair fixed.pairOrder pair left.value right.value fixed.left.localGates fixed.right.localGates
  let localWork := 64 * (2 * fixed.pairCount + 1) ^ 2 * (r + 1)
  ⟨{ xChecks := indexedCheckRows mul gen gen flip flip labels labels
      (xSizes.ordinals (k := table.size) (t := t) rowOrder (Equiv.refl (Fin f)) gEq) (fun h => (h, h))
      fixed.left.localData.check fixed.rightKernel
     zChecks := indexedCheckRows mul gen gen flip flip labels labels
      (zSizes.ordinals (k := table.size) (t := t) (Equiv.refl (Fin e)) rowOrder gEq) (fun h => (!h, h))
      fixed.leftKernel fixed.right.localData.check
     hadamards := hadamards.value
     cnots := cnots.value },
   rev.work + left.work + right.work + cnots.work + hadamards.work + localWork + period.work⟩

private theorem assembleIndexed_sizes_eq (t : ℕ) (table : State (fixed.seedCount * 2 ^ (8 * t)))
    (mul : ExtensionAddress table.size t → ExtensionAddress table.size t → Counted (ExtensionAddress table.size t))
    (inv : ExtensionAddress table.size t → Counted (ExtensionAddress table.size t))
    (gen : NativeLabel k₀ k₁ m → ExtensionAddress table.size t)
    (g : ℕ) (gEq : g = 2 ^ (table.size + 8 * t))
    (fiberSize : ℕ) (fiberEq : fiberSize = 2 * fixed.pairCount * g)
    (xSizes : CheckRowSizes r f g) (zSizes : CheckRowSizes e r g) :
    assembleIndexed fixed t table mul inv gen g gEq fiberSize fiberEq xSizes zSizes =
      assembleIndexed fixed t table mul inv gen (2 ^ (table.size + 8 * t)) rfl
        (2 * fixed.pairCount * 2 ^ (table.size + 8 * t)) rfl
        (CheckRowSizes.reference r f (2 ^ (table.size + 8 * t)))
        (CheckRowSizes.reference e r (2 ^ (table.size + 8 * t))) := by
  subst g
  subst fiberSize
  rw [xSizes.eq_reference, zSizes.eq_reference]

def compileIndexedUsing (t : ℕ) (table : State (fixed.seedCount * 2 ^ (8 * t)))
    (mul : ExtensionAddress table.size t → ExtensionAddress table.size t → Counted (ExtensionAddress table.size t))
    (inv : ExtensionAddress table.size t → Counted (ExtensionAddress table.size t))
    (gen : NativeLabel k₀ k₁ m → ExtensionAddress table.size t) :
    Counted (CompilationEntries (NativeLabel k₀ k₁ m) (ExtensionAddress table.size t) r e f) :=
  let group := extensionCardinalityWithWork table.size t
  let fiber := multiplyNatWithWork (2 * fixed.pairCount) group.value
  let xSizes := CheckRowSizes.prepareWithWork r f group.value
  let zSizes := CheckRowSizes.prepareWithWork e r group.value
  let compiled := assembleIndexed fixed t table mul inv gen group.value
    (extensionCardinalityWithWork_value table.size t) fiber.value
    (multiplyNatWithWork_value (2 * fixed.pairCount) group.value) xSizes.value zSizes.value
  ⟨compiled.value, compiled.work + (group.work + (fiber.work + xSizes.work + zSizes.work))⟩

private theorem compileIndexedUsing_value (t : ℕ) (table : State (fixed.seedCount * 2 ^ (8 * t)))
    (mul : ExtensionAddress table.size t → ExtensionAddress table.size t → Counted (ExtensionAddress table.size t))
    (inv : ExtensionAddress table.size t → Counted (ExtensionAddress table.size t))
    (gen : NativeLabel k₀ k₁ m → ExtensionAddress table.size t) :
    (compileIndexedUsing fixed t table mul inv gen).value =
      (assembleIndexed fixed t table mul inv gen (2 ^ (table.size + 8 * t)) rfl
        (2 * fixed.pairCount * 2 ^ (table.size + 8 * t)) rfl
        (CheckRowSizes.reference r f (2 ^ (table.size + 8 * t)))
        (CheckRowSizes.reference e r (2 ^ (table.size + 8 * t)))).value := by
  simp only [compileIndexedUsing]
  rw [assembleIndexed_sizes_eq]

set_option maxHeartbeats 1000000 in
theorem compileIndexedUsing_materialize (t : ℕ) (table : State (fixed.seedCount * 2 ^ (8 * t)))
    (mul : ExtensionAddress table.size t → ExtensionAddress table.size t → Counted (ExtensionAddress table.size t))
    (inv : ExtensionAddress table.size t → Counted (ExtensionAddress table.size t))
    (gen : NativeLabel k₀ k₁ m → ExtensionAddress table.size t) :
    (compileIndexedUsing fixed t table mul inv gen).value.materialize =
      compileUsing fixed t table (fun x y => (mul x y).value) (fun x => (inv x).value) gen := by
  simp only [compileIndexedUsing_value, assembleIndexed, indexOrderOfSize_self,
    CheckRowSizes.ordinals_reference, CompilationEntries.materialize, Counted.cacheOfFnWithWork_value,
    NativeIndexedCircuit.hadamardsWithWork_value, NativeIndexedCircuit.layersWithWork_value,
    NativeIndexedCircuit.hadamards_values, NativeIndexedCircuit.layers_values, familyPeriodWithWork_value,
    indexedLocalInverseWithWork_value addressEquality _ addressEquality_value,
    indexedLocalInverse_values, CountedIndexOrder.product, CountedIndexOrder.ofEquiv, packedAddressOrder_order,
    compileUsing, emitX, emitZ, emitFromLocal, Function.comp_def]
  congr 1
  · apply indexedCheckRows_values
    exact checkOrdinalWithWork_value _ _
  · apply indexedCheckRows_values
    exact checkOrdinalWithWork_value _ _

set_option maxHeartbeats 1500000 in
theorem compileIndexedUsing_query_work_le (t : ℕ) (table : State (fixed.seedCount * 2 ^ (8 * t)))
    (mul : ExtensionAddress table.size t → ExtensionAddress table.size t → Counted (ExtensionAddress table.size t))
    (inv : ExtensionAddress table.size t → Counted (ExtensionAddress table.size t))
    (gen : NativeLabel k₀ k₁ m → ExtensionAddress table.size t) (row slot site layer gate K : ℕ)
    (hm : ∀ x y, (mul x y).work ≤ K) (hi : ∀ x, (inv x).work ≤ K) :
    let output := (compileIndexedUsing fixed t table mul inv gen).value
    let degree := 2 * fixed.pairCount
    let g := 2 ^ (table.size + 8 * t)
    let E := extensionOrdinalWorkBound table.size t
    let F := indexWorkBound (degree * g) + E
    let indexWork := checkIndexWorkBound r f table.size t + checkIndexWorkBound e r table.size t
    let rowWork := indexWork + (degree * degree * (2 * K) + rowTraversalWork degree degree) +
      2 * (degree * degree + 1)
    let maxGateSize := output.materialize.gates.2.flatten.length
    let gateWork := E + 2 * K + F + 4 + 3 * indexWorkBound maxGateSize
    (CompilationEntries.readIncidence output.xChecks row slot).work ≤ rowWork ∧
      (CompilationEntries.readIncidence output.zChecks row slot).work ≤ rowWork ∧
      (output.hadamards.read site).work ≤ indexWorkBound (degree * degree * g) + (2 * (degree * degree + 1) + E) ∧
      (output.readCNOT layer gate).work ≤ 2 * (output.cnots.length + 1) + gateWork := by
  let labels := fixed.labelOrder
  let addr := packedAddressOrder table.size t
  let flip := fun p : NativeLabel k₀ k₁ m => (!p.1, p.2)
  let rows := Equiv.refl (Fin r)
  let addresses := extensionOrdinal table.size t
  let d := 2 * fixed.pairCount
  let g := 2 ^ (table.size + 8 * t)
  let E := extensionOrdinalWorkBound table.size t
  let F := indexWorkBound (d * g) + E
  let output := (compileIndexedUsing fixed t table mul inv gen).value
  have he (i : Fin g) : (addr.entry i).work ≤ E := extensionOrdinalWithWork_work_le i
  have hf (i : Fin (d * g)) : (((CountedIndexOrder.ofEquiv labels).product addr).entry i).work ≤ F := by
    simpa only [F, Nat.zero_add] using
      CountedIndexOrder.product_entry_work_le (CountedIndexOrder.ofEquiv labels) addr 0 E
        (fun _ => Nat.le_refl _) he i
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [compileIndexedUsing_value, assembleIndexed, CheckRowSizes.ordinals_reference]
    exact indexedIncidence_work_le mul gen gen flip flip labels labels
      (checkOrder rows (Equiv.refl (Fin f)) addresses) (checkOrdinalWithWork rows (Equiv.refl (Fin f)))
      (checkOrdinalWithWork_value _ _) (fun h => (h, h))
      fixed.left.localData.check fixed.rightKernel row slot K _ hm
      (fun i => (checkOrdinalWithWork_work_le _ _ i).trans (Nat.le_add_right _ _))
  · simp only [compileIndexedUsing_value, assembleIndexed, CheckRowSizes.ordinals_reference]
    exact indexedIncidence_work_le mul gen gen flip flip labels labels
      (checkOrder (Equiv.refl (Fin e)) rows addresses) (checkOrdinalWithWork (Equiv.refl (Fin e)) rows)
      (checkOrdinalWithWork_value _ _) (fun h => (!h, h))
      fixed.leftKernel fixed.right.localData.check row slot K _ hm
      (fun i => (checkOrdinalWithWork_work_le _ _ i).trans (Nat.le_add_left _ _))
  · simp only [compileIndexedUsing_value, assembleIndexed, indexOrderOfSize_self,
      NativeIndexedCircuit.hadamardsWithWork_value]
    exact IndexedEntries.read_work_le _ _
      (NativeIndexedCircuit.hadamards_entry_work_le fixed.left.localData.layout fixed.right.localData.layout
        labels labels addr E he) site
  · have hGates : IndexedEntries.LayersWithin (fun size => E + 2 * K + F + 4 + 3 * indexWorkBound size)
        output.cnots := by
      simp only [output, compileIndexedUsing_value, assembleIndexed, indexOrderOfSize_self,
        NativeIndexedCircuit.layersWithWork_value]
      apply NativeIndexedCircuit.layers_work
      · rw [indexedLocalInverseWithWork_value addressEquality _ addressEquality_value]
        exact indexedLocalInverse_entry_work_le fixed.left.localData _ addr mul inv false _ K E hm hi he
      · rw [indexedLocalInverseWithWork_value addressEquality _ addressEquality_value]
        exact indexedLocalInverse_entry_work_le fixed.right.localData _ addr mul inv true _ K E hm hi he
      · exact hf
      · exact hf
    exact CompilationEntries.readCNOT_index_work_le output layer gate (E + 2 * K + F + 4) hGates

set_option maxHeartbeats 1400000 in
/-- At fixed local data, the measured round and placement preparation
has cubic counted work in the seed order. The reverse generator table adds
one inversion per local label and the work of storing its entries. -/
private theorem assembleIndexed_preparation_work_le :
    ∃ D : ℕ, ∀ (t : ℕ) (table : State (fixed.seedCount * 2 ^ (8 * t)))
      (mul : ExtensionAddress table.size t → ExtensionAddress table.size t →
        Counted (ExtensionAddress table.size t))
      (inv : ExtensionAddress table.size t → Counted (ExtensionAddress table.size t))
      (gen : NativeLabel k₀ k₁ m → ExtensionAddress table.size t) (invBudget : ℕ),
      table.size ≤ fixed.seedCount * 2 ^ (8 * t) →
      (∀ x, (inv x).work ≤ invBudget) →
      (assembleIndexed fixed t table mul inv gen (2 ^ (table.size + 8 * t)) rfl
        (2 * fixed.pairCount * 2 ^ (table.size + 8 * t)) rfl
        (CheckRowSizes.reference r f (2 ^ (table.size + 8 * t)))
        (CheckRowSizes.reference e r (2 ^ (table.size + 8 * t)))).work ≤
        (2 * fixed.pairCount + 1) * (invBudget + Counted.tableControlWork (2 * fixed.pairCount)) +
          D * (2 ^ (8 * t)) ^ 3 := by
  let a := fixed.seedCount
  let d := 2 * fixed.pairCount
  let M := addressEqualityWorkConstant a + ((a + 2) + (10 * r + 4))
  let P := 2 ^ Nat.clog 2 (2 * r)
  let U (i : ℕ) := r * r * d + r * i * d + 1
  let F (i : ℕ) := OrderedTranslationTerms.sparseTermWorkFactor d r r +
    OrderedTranslationTerms.sparseTermWorkFactor d r i
  let Q := 1600 * (P + 1) ^ 3
  let C := (r + 1) + d * d + d + 1
  let b := Nat.clog 2 (C + 1)
  let B := b + (a + 1)
  let J := 120 * B ^ 2
  let D (i : ℕ) := F i * (2 * M + 10) + 60 * (P + 1) * U i + Q + J
  let L := 64 * (d + 1) ^ 2 * (r + 1)
  let Z := 2100 * (2 * r + 2) ^ 3
  let N := fixed.left.localGates.length + fixed.right.localGates.length + 1
  let H := 4 * (P + 1) * (U fixed.left.inputCount + U fixed.right.inputCount) + N
  let S := D fixed.left.inputCount + D fixed.right.inputCount + L + Z + (J + 4)
  refine ⟨S + H * (240 * B ^ 2 + 88), ?_⟩
  intro t table mul inv gen invBudget hsize hi
  let h := 2 ^ (8 * t)
  let g := 2 ^ (table.size + 8 * t)
  let w := b + (table.size + 8 * t)
  let T := 2 ^ familyPeriodExponent t r
  let q := table.size + 8 * t + 1
  let addr := packedAddressOrder table.size t
  let labels := fixed.labelOrder
  let rows := Equiv.refl (Fin r)
  let rev := Counted.cacheOfFnWithWork labels (fun a => inv (gen a))
  have hh : 0 < h := Nat.pow_pos (by decide)
  have hh₂ : h ≤ h ^ 2 := Nat.le_self_pow (by decide) _
  have hg : 0 < g := Nat.pow_pos (by decide)
  have hCap (z : ℕ) (hz : z ≤ C) : z * g < 2 ^ w := calc
    _ ≤ C * g := Nat.mul_le_mul_right _ hz
    _ < 2 ^ b * g := Nat.mul_lt_mul_of_pos_right (Nat.le_pow_clog (by decide) _) hg
    _ = _ := (pow_add 2 b (table.size + 8 * t)).symm
  have hSmall (z : ℕ) (hz : z ≤ C) : z < 2 ^ w :=
    (Nat.le_mul_of_pos_right _ hg).trans_lt (hCap z hz)
  have hOne : 1 < 2 ^ w := hSmall 1 (by dsimp only [C]; omega)
  have hGroup : g < 2 ^ w := by
    simpa only [Nat.one_mul] using hCap 1 (by dsimp only [C]; omega)
  have hw : w + 1 ≤ B * h := calc
    _ = b + (table.size + (8 * t + 1)) := by dsimp only [w]; omega
    _ ≤ b * h + (a * h + h) := Nat.add_le_add (Nat.le_mul_of_pos_right _ hh)
      (Nat.add_le_add hsize Nat.lt_two_pow_self)
    _ = _ := by dsimp only [B]; ring
  have hSquare : (w + 1) ^ 2 ≤ B ^ 2 * h ^ 2 :=
    (Nat.pow_le_pow_left hw 2).trans_eq (Nat.mul_pow ..)
  have hCost (K A : ℕ) : K * (w + 1) ^ 2 + A ≤ (K * B ^ 2 + A) * h ^ 2 := calc
    _ ≤ K * (B ^ 2 * h ^ 2) + A * h ^ 2 :=
      Nat.add_le_add (Nat.mul_le_mul_left _ hSquare) (Nat.le_mul_of_pos_right _ (Nat.pow_pos hh))
    _ = _ := by ring
  have hReadSize : (multiplyNatWithWork r g).work ≤ J * h ^ 2 := calc
    _ ≤ 120 * (w + 1) ^ 2 :=
      multiplyNatWithWork_work_le_of_fits (hSmall r (by dsimp only [C]; omega)) hGroup
    _ ≤ _ := by dsimp only [J]; rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left _ hSquare
  have hwidth : table.size + 8 * t ≤ (a + 1) * h := calc
    _ ≤ a * h + h := Nat.add_le_add hsize Nat.lt_two_pow_self.le
    _ = _ := by rw [Nat.add_mul, Nat.one_mul]
  have hComp (x y : ExtensionAddress table.size t) : (addressEquality x y).work ≤ M * h ^ 2 :=
    (addressEquality_work_le_polynomial hsize x y).trans (Nat.mul_le_mul_right _ (Nat.le_add_right ..))
  have hLookup : q ≤ M * h ^ 2 := calc
    _ ≤ (a + 1) * h + 1 * h := Nat.add_le_add hwidth (Nat.le_mul_of_pos_right _ hh)
    _ = (a + 2) * h := by ring
    _ ≤ _ := Nat.mul_le_mul (by dsimp only [M]; omega) hh₂
  have hWeight : 10 * r + 4 ≤ M * h ^ 2 :=
    (Nat.le_mul_of_pos_right _ (Nat.pow_pos hh)).trans
      (Nat.mul_le_mul_right _ (by dsimp only [M]; omega))
  have hScale : 2 * (M * h ^ 2) + 10 ≤ (2 * M + 10) * h ^ 2 := calc
    _ ≤ 2 * (M * h ^ 2) + 10 * h ^ 2 := Nat.add_le_add_left (Nat.le_mul_of_pos_right _ (Nat.pow_pos hh)) _
    _ = _ := by ring
  have hPeriodEq : T = P * h := by
    dsimp only [T, P, h, familyPeriodExponent]
    rw [pow_add]
  have hPeriod : T + 1 ≤ (P + 1) * h := calc
    _ = P * h + 1 := by rw [hPeriodEq]
    _ ≤ P * h + 1 * h := Nat.add_le_add_left (Nat.le_mul_of_pos_right _ hh) _
    _ = _ := by rw [Nat.add_mul]
  have hCursorWidth : (ordinalWidthWithWork T).value + 1 ≤ (P + 1) * (8 * t + 1) :=
    ordinalWidthWithWork_le_scaledPow hPeriodEq.le
  have hRead : ordinalReadWork 0 T ≤ 1600 * (P + 1) ^ 2 * h := calc
    _ ≤ 1600 * ((ordinalWidthWithWork T).value + 1) ^ 2 := ordinalReadWork_width_le _
    _ ≤ 1600 * ((P + 1) * (8 * t + 1)) ^ 2 :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hCursorWidth 2)
    _ = 1600 * (P + 1) ^ 2 * (8 * t + 1) ^ 2 := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ (seedWidth_sq_le t)
  have hCursor : (T + 1) * ordinalReadWork 0 T ≤ Q * h ^ 2 := calc
    _ ≤ ((P + 1) * h) * (1600 * (P + 1) ^ 2 * h) := Nat.mul_le_mul hPeriod hRead
    _ = _ := by dsimp only [Q]; ring
  have localBound (pivot : FixedPivotData (NativeLabel k₀ k₁ m) (Fin r))
      (generator : NativeLabel k₀ k₁ m → ExtensionAddress table.size t) (right : Bool) :
      let out := indexedLocalInverseWithWork addressEquality q pivot.localData
        (pivot.listing labels rows generator) addr mul inv right T
      out.work ≤ D pivot.inputCount * h ^ 2 := by
    let data := pivot.listing labels rows generator
    let out := indexedLocalInverseWithWork addressEquality q pivot.localData data addr mul inv right T
    have hw : out.work ≤ F pivot.inputCount * (2 * (M * h ^ 2) + 10) +
        (60 * (T + 1) * U pivot.inputCount + (T + 1) * ordinalReadWork 0 T) + (multiplyNatWithWork r g).work :=
      indexedLocalInverseWithWork_work_le addressEquality q addressEquality_value pivot.localData data
        addr mul inv right T (M * h ^ 2) hComp hLookup hWeight
    change out.work ≤ D pivot.inputCount * h ^ 2
    calc
      _ ≤ _ := hw
      _ ≤ F pivot.inputCount * ((2 * M + 10) * h ^ 2) +
          (60 * ((P + 1) * h ^ 2) * U pivot.inputCount + Q * h ^ 2) + J * h ^ 2 :=
        Nat.add_le_add (Nat.add_le_add
          (Nat.mul_le_mul_left _ hScale)
          (Nat.add_le_add (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _
            (hPeriod.trans (Nat.mul_le_mul_left _ hh₂)))) hCursor)) hReadSize
      _ = _ := by dsimp only [D]; ring
  let left := indexedLocalInverseWithWork addressEquality q fixed.left.localData
    (fixed.left.listing labels rows gen) addr mul inv false T
  let right := indexedLocalInverseWithWork addressEquality q fixed.right.localData
    (fixed.right.listing labels rows rev.value) addr mul inv true T
  let fibers := (CountedIndexOrder.ofEquiv labels).product addr
  let pair := Equiv.prodComm (NativePair k₀ k₁ m) Bool
  let hadamards := NativeIndexedCircuit.hadamardsWithWork fixed.left.localData.layout fixed.right.localData.layout
    labels labels addr
  let cnots := NativeIndexedCircuit.layersWithWork fixed.left.localData.layout fixed.right.localData.layout
    fibers fibers fixed.pairOrder pair fixed.pairOrder pair left.value right.value fixed.left.localGates fixed.right.localGates
  have hSource (pivot : FixedPivotData (NativeLabel k₀ k₁ m) (Fin r))
      (generator : NativeLabel k₀ k₁ m → ExtensionAddress table.size t) (isRight : Bool) :
      let out := indexedLocalInverseWithWork addressEquality q pivot.localData
        (pivot.listing labels rows generator) addr mul inv isRight T
      ∀ layer ∈ out.value, layer.size < 2 ^ w := by
    intro out layer hl
    have hs : layer.size ≤ (r + 1) * g := indexedLocalInverseWithWork_layer_size_le addressEquality q
      addressEquality_value pivot.localData (pivot.listing labels rows generator) addr mul inv isRight T layer hl
    exact hs.trans_lt (hCap (r + 1) (by dsimp only [C]; omega))
  have hLeftLen : left.value.length ≤ 4 * (T + 1) * U fixed.left.inputCount :=
    indexedLocalInverseWithWork_length_le addressEquality q addressEquality_value fixed.left.localData
      (fixed.left.listing labels rows gen) addr mul inv false T
  have hRightLen : right.value.length ≤ 4 * (T + 1) * U fixed.right.inputCount :=
    indexedLocalInverseWithWork_length_le addressEquality q addressEquality_value fixed.right.localData
      (fixed.right.listing labels rows rev.value) addr mul inv true T
  have hLength : left.value.length + right.value.length + fixed.left.localGates.length +
      fixed.right.localGates.length + 1 ≤ H * h := calc
    _ = left.value.length + right.value.length + N := by dsimp only [N]; ring
    _ ≤ 4 * (T + 1) * U fixed.left.inputCount + 4 * (T + 1) * U fixed.right.inputCount + N * h :=
      Nat.add_le_add (Nat.add_le_add hLeftLen hRightLen) (Nat.le_mul_of_pos_right _ hh)
    _ ≤ 4 * ((P + 1) * h) * U fixed.left.inputCount + 4 * ((P + 1) * h) * U fixed.right.inputCount + N * h :=
      Nat.add_le_add_right (Nat.add_le_add (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hPeriod))
        (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hPeriod))) _
    _ = _ := by dsimp only [H]; ring
  have hPair : fixed.pairCount < 2 ^ w := hSmall fixed.pairCount (by dsimp only [C, d]; omega)
  have hFiber : d * g < 2 ^ w := hCap d (by dsimp only [C]; omega)
  have hCNOT : cnots.work ≤ H * (240 * B ^ 2 + 88) * h ^ 3 := calc
    _ ≤ (left.value.length + right.value.length + fixed.left.localGates.length + fixed.right.localGates.length + 1) *
        (240 * (w + 1) ^ 2 + 88) :=
      NativeIndexedCircuit.layersWithWork_work_le fixed.left.localData.layout fixed.right.localData.layout
        fibers fibers fixed.pairOrder pair fixed.pairOrder pair left.value right.value fixed.left.localGates
        fixed.right.localGates hPair hPair hFiber hFiber hOne
        (hSource fixed.left gen false) (hSource fixed.right rev.value true)
    _ ≤ (H * h) * ((240 * B ^ 2 + 88) * h ^ 2) := Nat.mul_le_mul hLength (hCost 240 88)
    _ = _ := by ring
  have hHadamards : hadamards.work ≤ (J + 4) * h ^ 2 := calc
    _ ≤ 120 * (w + 1) ^ 2 + 4 :=
      NativeIndexedCircuit.hadamardsWithWork_work_le fixed.left.localData.layout fixed.right.localData.layout
        labels labels addr (hSmall (d * d) (by dsimp only [C]; omega)) hGroup
    _ ≤ _ := hCost 120 4
  let reverseBudget := (d + 1) * (invBudget + Counted.tableControlWork d)
  have hRev : rev.work ≤ reverseBudget :=
    Counted.cacheOfFnWithWork_work_le labels (fun a => inv (gen a)) invBudget (fun a => hi (gen a))
  simp only [assembleIndexed, indexOrderOfSize_self, familyPeriodWithWork_value]
  change rev.work + left.work + right.work + cnots.work + hadamards.work +
    L + (familyPeriodWithWork t r).work ≤ reverseBudget + (S + H * (240 * B ^ 2 + 88)) * h ^ 3
  calc
    _ ≤ reverseBudget + D fixed.left.inputCount * h ^ 2 + D fixed.right.inputCount * h ^ 2 +
        H * (240 * B ^ 2 + 88) * h ^ 3 + (J + 4) * h ^ 2 + L * h ^ 2 + Z * h ^ 2 :=
      Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
        (Nat.add_le_add hRev (localBound fixed.left gen false)) (localBound fixed.right rev.value true))
        hCNOT) hHadamards) (Nat.le_mul_of_pos_right _ (Nat.pow_pos hh))) (familyPeriodWithWork_work_le t r)
    _ = reverseBudget + S * h ^ 2 + H * (240 * B ^ 2 + 88) * h ^ 3 := by dsimp only [S]; ring
    _ ≤ reverseBudget + S * h ^ 3 + H * (240 * B ^ 2 + 88) * h ^ 3 :=
      Nat.add_le_add_right (Nat.add_le_add_left
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hh (by decide))) _) _
    _ = _ := by ring

attribute [local irreducible] extensionCardinalityWithWork CheckRowSizes.prepareWithWork

private theorem compilerCardinalities_work_le (a d r e f : ℕ) :
    ∃ K : ℕ, ∀ k t : ℕ, k ≤ a * 2 ^ (8 * t) →
      let g := (extensionCardinalityWithWork k t).value
      (extensionCardinalityWithWork k t).work + ((multiplyNatWithWork d g).work +
        (CheckRowSizes.prepareWithWork r f g).work + (CheckRowSizes.prepareWithWork e r g).work) ≤
          K * (2 ^ (8 * t)) ^ 3 := by
  let C := d + r + e + f + 2 + r * f + e * r
  let b := Nat.clog 2 (C + 1)
  let B := b + (a + 1)
  let G := 2056 * (a + 1) ^ 3
  let S := 840 * B ^ 2 + 24
  refine ⟨G + S, ?_⟩
  intro k t hsize
  let h := 2 ^ (8 * t)
  let g := 2 ^ (k + 8 * t)
  let w := b + (k + 8 * t)
  have hh : 0 < h := Nat.pow_pos (by decide)
  have hg : 0 < g := Nat.pow_pos (by decide)
  have hCap (z : ℕ) (hz : z ≤ C) : z * g < 2 ^ w := calc
    _ ≤ C * g := Nat.mul_le_mul_right _ hz
    _ < 2 ^ b * g := Nat.mul_lt_mul_of_pos_right (Nat.le_pow_clog (by decide) _) hg
    _ = _ := (pow_add 2 b (k + 8 * t)).symm
  have hSmall (z : ℕ) (hz : z ≤ C) : z < 2 ^ w :=
    (Nat.le_mul_of_pos_right _ hg).trans_lt (hCap z hz)
  have hGroup : g < 2 ^ w := by simpa only [Nat.one_mul] using hCap 1 (by dsimp only [C]; omega)
  have hTwo : 2 < 2 ^ w := hSmall 2 (by dsimp only [C]; omega)
  have hw : w + 1 ≤ B * h := calc
    _ = b + (k + (8 * t + 1)) := by dsimp only [w]; omega
    _ ≤ b * h + (a * h + h) := Nat.add_le_add (Nat.le_mul_of_pos_right _ hh)
      (Nat.add_le_add hsize Nat.lt_two_pow_self)
    _ = _ := by dsimp only [B]; ring
  have hSquare : (w + 1) ^ 2 ≤ B ^ 2 * h ^ 2 :=
    (Nat.pow_le_pow_left hw 2).trans_eq (Nat.mul_pow ..)
  have hCheck (x y : ℕ) (hx : x ≤ C) (hy : y ≤ C) (hxy : x * y ≤ C) :
      (CheckRowSizes.prepareWithWork x y g).work ≤ 360 * (w + 1) ^ 2 + 12 := by
    have hp : x * (y * g) < 2 ^ w := (Nat.mul_assoc x y g) ▸ hCap (x * y) hxy
    exact CheckRowSizes.prepareWithWork_work_le hTwo (hSmall x hx) (hSmall y hy) hGroup (hCap y hy) hp
  have hx := hCheck r f (by dsimp only [C]; omega) (by dsimp only [C]; omega) (by dsimp only [C]; omega)
  have hz := hCheck e r (by dsimp only [C]; omega) (by dsimp only [C]; omega) (by dsimp only [C]; omega)
  have hf := multiplyNatWithWork_work_le_of_fits (hSmall d (by dsimp only [C]; omega)) hGroup
  have hProducts : (multiplyNatWithWork d g).work + (CheckRowSizes.prepareWithWork r f g).work +
      (CheckRowSizes.prepareWithWork e r g).work ≤ S * h ^ 2 := calc
    _ ≤ 120 * (w + 1) ^ 2 + (360 * (w + 1) ^ 2 + 12) + (360 * (w + 1) ^ 2 + 12) :=
      Nat.add_le_add (Nat.add_le_add hf hx) hz
    _ = 840 * (w + 1) ^ 2 + 24 := by ring
    _ ≤ 840 * (B ^ 2 * h ^ 2) + 24 * h ^ 2 :=
      Nat.add_le_add (Nat.mul_le_mul_left _ hSquare) (Nat.le_mul_of_pos_right _ (Nat.pow_pos hh))
    _ = _ := by dsimp only [S]; ring
  have hGroupEq := extensionCardinalityWithWork_value k t
  have hX := congrArg (fun n => (CheckRowSizes.prepareWithWork r f n).work) hGroupEq
  have hZ := congrArg (fun n => (CheckRowSizes.prepareWithWork e r n).work) hGroupEq
  dsimp only
  rw [hX, hZ, hGroupEq]
  change (extensionCardinalityWithWork k t).work + ((multiplyNatWithWork d g).work +
    (CheckRowSizes.prepareWithWork r f g).work + (CheckRowSizes.prepareWithWork e r g).work) ≤ (G + S) * h ^ 3
  rw [Nat.add_mul]
  exact Nat.add_le_add (extensionCardinalityWithWork_work_le hsize)
    (hProducts.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hh (by decide))))

/-- Combine the measured inverse placement, reverse generators, and index sizes. -/
theorem compileIndexedUsing_preparation_work_le :
    ∃ D : ℕ, ∀ (t : ℕ) (table : State (fixed.seedCount * 2 ^ (8 * t)))
      (mul : ExtensionAddress table.size t → ExtensionAddress table.size t →
        Counted (ExtensionAddress table.size t))
      (inv : ExtensionAddress table.size t → Counted (ExtensionAddress table.size t))
      (gen : NativeLabel k₀ k₁ m → ExtensionAddress table.size t) (invBudget : ℕ),
      table.size ≤ fixed.seedCount * 2 ^ (8 * t) →
      (∀ x, (inv x).work ≤ invBudget) →
      (compileIndexedUsing fixed t table mul inv gen).work ≤
        (2 * fixed.pairCount + 1) * (invBudget + Counted.tableControlWork (2 * fixed.pairCount)) +
          D * (2 ^ (8 * t)) ^ 3 := by
  obtain ⟨P, hP⟩ := assembleIndexed_preparation_work_le fixed
  obtain ⟨K, hK⟩ := compilerCardinalities_work_le fixed.seedCount (2 * fixed.pairCount) r e f
  refine ⟨P + K, ?_⟩
  intro t table mul inv gen invBudget hsize hi
  simp only [compileIndexedUsing]
  rw [assembleIndexed_sizes_eq]
  refine (Nat.add_le_add (hP t table mul inv gen invBudget hsize hi) (hK table.size t hsize)).trans_eq ?_
  rw [Nat.add_mul P K ((2 ^ (8 * t)) ^ 3), Nat.add_assoc]

structure IndexedCompilationWithSeed (t : ℕ) where
  seed : State (fixed.seedCount * 2 ^ (8 * t))
  output : CompilationEntries (NativeLabel k₀ k₁ m) (ExtensionAddress seed.size t) r e f

private def prepareIndexedUsing (t : ℕ) (prepared : PreparedSeed fixed.seedCount t)
    (s : AmplifiedSeedLabel SLThreeLazyLabel k₀ → Ordinal t) :
    Counted (IndexedCompilationWithSeed fixed t) := do
  let formulas ← prepareAddressFormulasWithWork prepared.basis.size t
  let mul := evaluatePreparedFromBitsWithWork prepared.tables formulas.multiply
  let inv := evaluatePreparedFromBitsWithWork prepared.tables formulas.invert
  let gen ← Ordered.generatorTableWithWork fixed.seedOrder fixed.labelOrder prepared.basis s mul (fun x => inv x x)
  let output ← compileIndexedUsing fixed t prepared.basis mul (fun x => inv x x) gen
  pure ⟨prepared.basis, output⟩

/-- Prepare one level for indexed queries without expanding all rows or gates. -/
def compileIndexedWithWork (t : ℕ) : Counted (IndexedCompilationWithSeed fixed t) := do
  let s ← seedGeneratorTable fixed t
  let prepared ← prepareUsingSeedGenerators fixed t s
  prepareIndexedUsing fixed t prepared s

set_option maxHeartbeats 1000000 in
theorem compileIndexedWithWork_work (t : ℕ) :
    let table := familyBasisTable fixed.seedOrder t fixed.seedMatrix
    let bits := buildTables table
    let mul := evaluateFromBitsWithWork bits multiplyFormula
    let inv := fun x => evaluateFromBitsWithWork bits invertFormula x x
    let gen := Ordered.generatorTableWithWork fixed.seedOrder fixed.labelOrder table
      (amplifiedSeedAddress t k₀) mul inv
    (compileIndexedWithWork fixed t).work = (seedGeneratorTable fixed t).work +
      ((prepareFamilyWithWork fixed t).work + ((prepareAddressFormulasWithWork table.size t).work +
        (gen.work + (compileIndexedUsing fixed t table mul inv gen.value).work))) := by
  dsimp only
  simp only [compileIndexedWithWork, Counted.bind_work, seedGeneratorTable_value, prepareUsingSeedGenerators_ref]
  rw [prepareFamilyWithWork_value fixed t]
  simp only [prepareIndexedUsing, Counted.bind_work, Counted.pure_work, Nat.add_zero,
    prepareAddressFormulasWithWork_value, evaluatePreparedFromBitsWithWork_eq]

private def indexedReference (t : ℕ) : IndexedCompilationWithSeed fixed t :=
  let table := familyBasisTable fixed.seedOrder t fixed.seedMatrix
  let bits := buildTables table
  let mul := evaluateFromBitsWithWork bits multiplyFormula
  let inv := evaluateFromBitsWithWork bits invertFormula
  let gen := familyGeneratorAddress fixed.seedOrder t table k₁ m
  ⟨table, (compileIndexedUsing fixed t table mul (fun x => inv x x) gen).value⟩

set_option maxHeartbeats 1200000 in
private theorem prepareIndexedUsing_ref (t : ℕ) :
    let table := familyBasisTable fixed.seedOrder t fixed.seedMatrix
    (prepareIndexedUsing fixed t ⟨table, buildTables table⟩ (amplifiedSeedAddress t k₀)).value =
      indexedReference fixed t := by
  let table := familyBasisTable fixed.seedOrder t fixed.seedMatrix
  let mul := evaluateFromBitsWithWork (buildTables table) multiplyFormula
  let inv := evaluateFromBitsWithWork (buildTables table) invertFormula
  have hm (x y : fixed.address t) : (mul x y).value = multiplyExtension table x y :=
    (evaluateFromBitsWithWork_multiply_value _ x y).trans (multiplyFromBits_eq table x y)
  have hi (x : fixed.address t) : (inv x x).value = invertExtension table x :=
    (evaluateFromBitsWithWork_invert_value _ x).trans (invertFromBits_eq table x)
  have hg : (Ordered.generatorTableWithWork fixed.seedOrder fixed.labelOrder table
      (amplifiedSeedAddress t k₀) mul (fun x => inv x x)).value =
        familyGeneratorAddress fixed.seedOrder t table k₁ m :=
    Ordered.generatorTableWithWork_value fixed.seedOrder fixed.labelOrder table _ mul _ hm hi
  simp only [prepareIndexedUsing, Counted.bind_value, Counted.pure_value, prepareAddressFormulasWithWork_value,
    evaluatePreparedFromBitsWithWork_eq]
  change ⟨table, (compileIndexedUsing fixed t table mul (fun x => inv x x)
    (Ordered.generatorTableWithWork fixed.seedOrder fixed.labelOrder table
      (amplifiedSeedAddress t k₀) mul (fun x => inv x x)).value).value⟩ = indexedReference fixed t
  rw [hg]
  rfl

private theorem compileIndexedWithWork_ref (t : ℕ) :
    (compileIndexedWithWork fixed t).value = indexedReference fixed t := by
  simp only [compileIndexedWithWork, Counted.bind_value, seedGeneratorTable_value, prepareUsingSeedGenerators_ref]
  exact (congrArg (fun p => (prepareIndexedUsing fixed t p (amplifiedSeedAddress t k₀)).value)
    (prepareFamilyWithWork_value fixed t)).trans (prepareIndexedUsing_ref fixed t)

/-- The readers recover the same output in the same order as the full compiler. -/
theorem compileIndexedWithWork_agrees (t : ℕ) :
    let ready := (compileIndexedWithWork fixed t).value
    (⟨ready.seed, ready.output.materialize⟩ : CompilationWithSeed fixed t) =
      ⟨familyBasisTable fixed.seedOrder t fixed.seedMatrix, compile fixed t⟩ := by
  dsimp only
  rw [compileIndexedWithWork_ref]
  simp only [indexedReference, compileIndexedUsing_materialize, evaluateFromBitsWithWork_multiply_value,
    evaluateFromBitsWithWork_invert_value, multiplyFromBits_eq, invertFromBits_eq, compile]

set_option maxHeartbeats 1700000 in
/-- A single query has polylogarithmic address work and descriptor visits
once the indexed compiler data has been prepared. -/
theorem compileIndexedWithWork_query_polylog :
    ∃ C : ℕ, ∀ t row slot site layer gate : ℕ,
      let G := familyGroup fixed.seedMatrix t
      let _ : Fintype G := familyGroupFintype fixed.seedMatrix t
      let A := NativeLabel k₀ k₁ m
      let n := Fintype.card (Face A A G)
      let output := (compileIndexedWithWork fixed t).value.output
      (CompilationEntries.readIncidence output.xChecks row slot).work ≤ C * (Nat.log 2 n) ^ 7 ∧
        (CompilationEntries.readIncidence output.zChecks row slot).work ≤ C * (Nat.log 2 n) ^ 7 ∧
        (output.hadamards.read site).work ≤ C * (Nat.log 2 n) ^ 7 ∧
        (output.readCNOT layer gate).work ≤ C * (Nat.log 2 n) ^ 7 := by
  obtain ⟨D, gates, hResources⟩ := hasLogarithmicCompilationResources fixed
  let N := (2 * fixed.pairCount) * (2 * fixed.pairCount)
  let C := memoryOperationConstant fixed.seedCount
  let I := checkIndexWorkConstant fixed.seedCount r f + checkIndexWorkConstant fixed.seedCount e r
  let M := extensionOrdinalWorkConstant fixed.seedCount
  let J := indexWorkConstant (gates + 1)
  let support := rowTraversalWork (2 * fixed.pairCount) (2 * fixed.pairCount)
  let R := I + 2 * N * C + support + 2 * (N + 1)
  let H := J + (2 * (N + 1) + M)
  let S := 2 * D + (M + 2 * C + (J + M) + 4 + 3 * J)
  refine ⟨R + H + S, fun t row slot site layer gate => ?_⟩
  let G := familyGroup fixed.seedMatrix t
  let : Fintype G := familyGroupFintype fixed.seedMatrix t
  let A := NativeLabel k₀ k₁ m
  let n := Fintype.card (Face A A G)
  let L := Nat.log 2 n
  let K := C * L ^ 7
  let table := familyBasisTable fixed.seedOrder t fixed.seedMatrix
  let bits := buildTables table
  let mul := evaluateFromBitsWithWork bits multiplyFormula
  let inv := fun x => evaluateFromBitsWithWork bits invertFormula x x
  let gen := familyGeneratorAddress fixed.seedOrder t table k₁ m
  let output := (compileIndexedUsing fixed t table mul inv gen).value
  let indexWork := checkIndexWorkBound r f table.size t + checkIndexWorkBound e r table.size t
  let d := 2 * fixed.pairCount
  let g := 2 ^ (table.size + 8 * t)
  let E := extensionOrdinalWorkBound table.size t
  let F := indexWorkBound (d * g) + E
  let gateSize := output.materialize.gates.2.flatten.length
  let cap := (gates + 1) * n * L
  have hm (x y : fixed.address t) : (mul x y).work ≤ K := by
    rw [show (mul x y).work = memoryOperationWork bits x y multiplyFormula from evaluateFromBitsWithWork_work ..]
    exact (compile_address_operation_work fixed t x y).1
  have hi (x : fixed.address t) : (inv x).work ≤ K := by
    rw [show (inv x).work = memoryOperationWork bits x x invertFormula from evaluateFromBitsWithWork_work ..]
    exact (compile_address_operation_work fixed t x x).2
  obtain ⟨hx, hz, hh, hg⟩ := compileIndexedUsing_query_work_le fixed t table mul inv gen
    row slot site layer gate K hm hi
  have hRef : output.materialize = compile fixed t := by
    refine (compileIndexedUsing_materialize fixed t table mul inv gen).trans ?_
    simp only [compile, mul, inv, bits, gen, table, evaluateFromBitsWithWork_multiply_value,
      evaluateFromBitsWithWork_invert_value, multiplyFromBits_eq, invertFromBits_eq]
  obtain ⟨hDepth, hGate⟩ := CompilationEntries.cnot_resources_le output (compile fixed t)
    hRef n L D gates (hResources t).1 (hResources t).2
  have hL : 0 < L := (Nat.pow_pos (by decide : 0 < 2)).trans_le (seed_order_le_log_block fixed t)
  have hp : L ≤ L ^ 7 := by
    simpa only [pow_one] using Nat.pow_le_pow_right hL (by decide : 1 ≤ 7)
  have hSize : table.size ≤ fixed.seedCount * 2 ^ (8 * t) := kernelColumns_size_le _
  have hScale : (2 ^ (8 * t)) ^ 2 ≤ L ^ 7 :=
    (Nat.pow_le_pow_left (seed_order_le_log_block fixed t) 2).trans (Nat.pow_le_pow_right hL (by decide))
  have hIndex : indexWork ≤ I * L ^ 7 :=
    (Nat.add_le_add ((checkIndexWorkBound_polynomial (c := r) (d := f) hSize).trans
      (Nat.mul_le_mul_left _ hScale)) ((checkIndexWorkBound_polynomial (c := e) (d := r) hSize).trans
        (Nat.mul_le_mul_left _ hScale))).trans_eq (Nat.add_mul ..).symm
  have hR : indexWork + (N * (2 * K) + support) + 2 * (N + 1) ≤ R * L ^ 7 := calc
    _ ≤ I * L ^ 7 + (N * (2 * K) + support * L ^ 7) + 2 * (N + 1) * L ^ 7 :=
      Nat.add_le_add (Nat.add_le_add hIndex (Nat.add_le_add_left (Nat.le_mul_of_pos_right _ (Nat.pow_pos hL)) _))
        (Nat.le_mul_of_pos_right _ (Nat.pow_pos hL))
    _ = _ := by dsimp only [K, R]; ring
  have hE : E ≤ M * L ^ 7 :=
    (extensionOrdinalWorkBound_polynomial hSize).trans (Nat.mul_le_mul_left _ hScale)
  have hN : n ≤ cap :=
    (Nat.le_mul_of_pos_left _ (Nat.succ_pos gates)).trans (Nat.le_mul_of_pos_right _ hL)
  have hd : 0 < d := by
    rw [← Fintype.card_fin d, Fintype.card_congr fixed.labelOrder]
    exact Fintype.card_pos
  have hBlock : d * d * g = n := (compile_block_card fixed t).symm
  have hFiber : d * g ≤ n := calc
    _ ≤ d * (d * g) := Nat.le_mul_of_pos_left _ hd
    _ = d * d * g := (Nat.mul_assoc d d g).symm
    _ = n := hBlock
  have hBit (size : ℕ) (hsize : size ≤ cap) : indexWorkBound size ≤ J * L ^ 7 :=
    (indexWorkBound_block (c := gates + 1) hL hsize).trans
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hL (by decide : 2 ≤ 7)))
  have hF : F ≤ (J + M) * L ^ 7 :=
    (Nat.add_le_add (hBit _ (hFiber.trans hN)) hE).trans_eq (Nat.add_mul ..).symm
  have hH : indexWorkBound (N * g) + (2 * (N + 1) + E) ≤ H * L ^ 7 := calc
    _ ≤ J * L ^ 7 + (2 * (N + 1) * L ^ 7 + M * L ^ 7) :=
      Nat.add_le_add (hBit _ (hBlock.le.trans hN))
        (Nat.add_le_add (Nat.le_mul_of_pos_right _ (Nat.pow_pos hL)) hE)
    _ = _ := by dsimp only [H]; ring
  have hS : 2 * (output.cnots.length + 1) + (E + 2 * K + F + 4 + 3 * indexWorkBound gateSize) ≤
      S * L ^ 7 := calc
    _ ≤ 2 * (D * L ^ 7) + (M * L ^ 7 + 2 * K + (J + M) * L ^ 7 + 4 * L ^ 7 + 3 * (J * L ^ 7)) :=
      Nat.add_le_add (Nat.mul_le_mul_left _ (hDepth.trans (Nat.mul_le_mul_left _ hp)))
        (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add_right hE _) hF)
          (Nat.le_mul_of_pos_right _ (Nat.pow_pos hL))) (Nat.mul_le_mul_left _ (hBit _ hGate)))
    _ = _ := by dsimp only [K, S]; ring
  have hUp (c : ℕ) (h : c ≤ R + H + S) : c * L ^ 7 ≤ (R + H + S) * L ^ 7 :=
    Nat.mul_le_mul_right _ h
  have hRow := hUp R ((Nat.le_add_right R H).trans (Nat.le_add_right (R + H) S))
  have hSite := hUp H ((Nat.le_add_left H R).trans (Nat.le_add_right (R + H) S))
  have hCNOT := hUp S (Nat.le_add_left S (R + H))
  dsimp only
  rw [compileIndexedWithWork_ref]
  exact ⟨hx.trans (hR.trans hRow), hz.trans (hR.trans hRow),
    hh.trans (hH.trans hSite), hg.trans (hS.trans hCNOT)⟩

end QLDPCEncoding.CongruenceSeed.SLThreeAddress
