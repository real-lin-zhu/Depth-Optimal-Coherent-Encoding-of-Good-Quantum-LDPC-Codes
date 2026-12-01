import QLDPCEncoding.IndexedEntries
import QLDPCEncoding.NativeAddressWork

/-!
# Direct access to native check rows and base inverse gates

Each row uses the usual corner map. Each gate uses one descriptor and
one packed group address. The descriptor list can be assembled before
any of the large address loops are run.
-/

namespace QLDPCEncoding

open CNOTProgram
open OrderedTranslationTerms (enumerate shiftedTerms)

theorem enumerate_eq_ofFn {A : Type*} {n : ℕ} (order : Fin n ≃ A) :
    enumerate order = List.ofFn fun i => order i := by
  simp only [enumerate, List.finRange, List.map_ofFn, Function.comp_def]

namespace OrderedNativeChecks

variable {A B C D X : Type} {a b m : ℕ}
variable (mul : X → X → Counted X) (genL : A → X) (genR : B → X)
  (flipL : A → A) (flipR : B → B) (as : Fin a ≃ A) (bs : Fin b ≃ B)

def indexedRows (order : Fin m ≃ Bool × Face C D X) (corner : Bool → Bool × Bool)
    (u : C → Bits A) (v : D → Bits B) :
    IndexedEntries ((Bool × Face C D X) × List (Face A B X)) :=
  ⟨m, fun i => rowWithWork mul genL genR flipL flipR as bs corner u v (order i)⟩

theorem indexedRows_values (order : Fin m ≃ Bool × Face C D X) (corner : Bool → Bool × Bool)
    (u : C → Bits A) (v : D → Bits B) :
    (indexedRows mul genL genR flipL flipR as bs order corner u v).values =
      emitRows (fun x y => (mul x y).value) genL genR flipL flipR as bs order corner u v := by
  simp only [indexedRows, IndexedEntries.values, rowWithWork_value, emitRows,
    enumerate_eq_ofFn, List.map_ofFn, Function.comp_def]

theorem indexedRows_entry_work_le (order : Fin m ≃ Bool × Face C D X) (corner : Bool → Bool × Bool)
    (u : C → Bits A) (v : D → Bits B) (K : ℕ) (h : ∀ x y, (mul x y).work ≤ K)
    (i : Fin (indexedRows mul genL genR flipL flipR as bs order corner u v).size) :
    ((indexedRows mul genL genR flipL flipR as bs order corner u v).entry i).work ≤
      a * b * (2 * K) :=
  rowWithWork_work_le mul genL genR flipL flipR as bs K h corner u v (order i)

end OrderedNativeChecks

namespace OrderedInverseCircuit

open OrderedTranslationGates
open BinaryWordWork (indexWorkBound)

variable {I J X : Type} {n j : ℕ}
variable (rows : Fin j ≃ J) (addresses : CountedIndexOrder n X)
  (mul : X → X → Counted X) (inv : X → Counted X) (right : Bool)

private def readEntry (swap : Bool) (r : Fin j) (i : Fin n) :
    Counted (CNOT (Wires (I × X) (J × X))) :=
  (fun x => readGate swap ((rows r, x), (rows r, x))) <$> addresses.entry i

def indexedInstruction : Instruction I J X → IndexedEntries (CNOT (Wires (I × X) (J × X)))
  | .load term => ⟨n, fun i => do
      let x ← addresses.entry i
      loadGate <$> edgeWithWork mul inv right term x⟩
  | .bank swap term => ⟨n, fun i => do
      let x ← addresses.entry i
      bankGate swap <$> edgeWithWork mul inv right term x⟩
  | .read swap => IndexedEntries.product (readEntry rows addresses swap)

/-- Reuse the prepared size in both read layers of an inverse schedule. -/
def indexedInstructionOfReadSize (size : ℕ) (spec : size = j * n) :
    Instruction I J X → IndexedEntries (CNOT (Wires (I × X) (J × X)))
  | .read swap => IndexedEntries.productOfSize size spec (readEntry rows addresses swap)
  | .load term => indexedInstruction rows addresses mul inv right (.load term)
  | .bank swap term => indexedInstruction rows addresses mul inv right (.bank swap term)

theorem indexedInstructionOfReadSize_eq (size : ℕ) (spec : size = j * n) (layer : Instruction I J X) :
    indexedInstructionOfReadSize rows addresses mul inv right size spec layer =
      indexedInstruction rows addresses mul inv right layer := by
  cases layer with
  | read swap => exact IndexedEntries.productOfSize_eq _ _ _
  | load term => rfl
  | bank swap term => rfl

theorem indexedInstruction_size_le (layer : Instruction I J X) :
    (indexedInstruction rows addresses mul inv right layer).size ≤ (j + 1) * n := by
  rw [Nat.add_mul, Nat.one_mul]
  cases layer with
  | load term => exact Nat.le_add_left _ _
  | bank swap term => exact Nat.le_add_left _ _
  | read swap => exact Nat.le_add_right _ _

theorem indexedInstruction_values (layer : Instruction I J X) :
    (indexedInstruction rows addresses mul inv right layer).values =
      emit rows addresses.order (fun x y => (mul x y).value) (fun x => (inv x).value) right layer := by
  cases layer with
  | load term =>
    simp only [indexedInstruction, IndexedEntries.values, Counted.bind_value, Counted.map_value,
      addresses.entry_value, edgeWithWork_value, emit, edges, enumerate_eq_ofFn, List.map_ofFn, Function.comp_def]
  | bank swap term =>
    simp only [indexedInstruction, IndexedEntries.values, Counted.bind_value, Counted.map_value,
      addresses.entry_value, edgeWithWork_value, emit, edges, enumerate_eq_ofFn, List.map_ofFn, Function.comp_def]
  | read swap =>
    rw [indexedInstruction, IndexedEntries.values_product]
    simp only [readEntry, Counted.map_value, addresses.entry_value, emit, readEdges, SProd.sprod, List.product,
      List.flatMap_def, List.map_flatten, enumerate_eq_ofFn, List.map_ofFn, Function.comp_def]

theorem indexedInstruction_entry_work_le (K E : ℕ) (hm : ∀ x y, (mul x y).work ≤ K)
    (hi : ∀ x, (inv x).work ≤ K) (he : ∀ x, (addresses.entry x).work ≤ E) (layer : Instruction I J X)
    (i : Fin (indexedInstruction rows addresses mul inv right layer).size) :
    ((indexedInstruction rows addresses mul inv right layer).entry i).work ≤
      E + 2 * K + indexWorkBound (indexedInstruction rows addresses mul inv right layer).size := by
  cases layer with
  | load term =>
    exact (Nat.add_le_add (he i) (edgeWithWork_work_le mul inv right K hm hi term (addresses.entry i).value)).trans
      (Nat.le_add_right _ _)
  | bank swap term =>
    exact (Nat.add_le_add (he i) (edgeWithWork_work_le mul inv right K hm hi term (addresses.entry i).value)).trans
      (Nat.le_add_right _ _)
  | read swap =>
    exact (IndexedEntries.product_entry_work_le _ E (fun _ s => he s) i).trans
      (by change indexWorkBound (j * n) + E ≤ E + 2 * K + indexWorkBound (j * n); omega)

def indexedSchedule (U : List (TranslationTerm J J X)) (V : List (TranslationTerm I J X)) (T : ℕ) :
    List (IndexedEntries (CNOT (Wires (I × X) (J × X)))) :=
  (schedule U V T).map (indexedInstruction rows addresses mul inv right)

theorem indexedSchedule_values (U : List (TranslationTerm J J X)) (V : List (TranslationTerm I J X)) (T : ℕ) :
    (indexedSchedule rows addresses mul inv right U V T).map IndexedEntries.values =
      emitSchedule rows addresses.order (fun x y => (mul x y).value) (fun x => (inv x).value) right U V T := by
  simp only [indexedSchedule, List.map_map, Function.comp_def, indexedInstruction_values, emitSchedule]

theorem indexedSchedule_entry_work_le (K E : ℕ) (hm : ∀ x y, (mul x y).work ≤ K)
    (hi : ∀ x, (inv x).work ≤ K) (he : ∀ x, (addresses.entry x).work ≤ E)
    (U : List (TranslationTerm J J X)) (V : List (TranslationTerm I J X)) (T : ℕ) :
    ∀ layer ∈ indexedSchedule rows addresses mul inv right U V T,
      ∀ i, (layer.entry i).work ≤ E + 2 * K + indexWorkBound layer.size := by
  intro layer h i
  obtain ⟨descriptor, _, rfl⟩ := List.mem_map.mp h
  exact indexedInstruction_entry_work_le rows addresses mul inv right K E hm hi he descriptor i

end OrderedInverseCircuit

namespace NativeEncoderCompilation

variable {A C X : Type} {n : ℕ} [Fintype A] [Fintype C] [DecidableEq A] [DecidableEq X]

def indexedLocalInverse (localData : LocalInverseData A C)
    (data : InverseListingData A C ↥localData.layout.inputLabels X) (order : CountedIndexOrder n X)
    (mul : X → X → Counted X) (inv : X → Counted X) (right : Bool) (T : ℕ) :
    List (IndexedEntries (CNOT (Wires (↥localData.layout.inputLabels × X) (C × X)))) :=
  OrderedInverseCircuit.indexedSchedule data.rowOrder order mul inv right
    (shiftedTerms data.rowOrder data.rowOrder data.labelOrder data.generator localData.flip
      data.normalizer localData.check (localData.localChange.submatrix id localData.layout.second))
    (shiftedTerms data.rowOrder data.inputOrder data.labelOrder data.generator localData.flip
      data.normalizer localData.check (localData.localChange.submatrix id Subtype.val)) T

theorem indexedLocalInverse_values (localData : LocalInverseData A C)
    (data : InverseListingData A C ↥localData.layout.inputLabels X) (order : CountedIndexOrder n X)
    (mul : X → X → Counted X) (inv : X → Counted X) (right : Bool) (T : ℕ) :
    (indexedLocalInverse localData data order mul inv right T).map IndexedEntries.values =
      emitLocalInverse localData data order.order (fun x y => (mul x y).value) (fun x => (inv x).value) right T := by
  simp only [indexedLocalInverse, OrderedInverseCircuit.indexedSchedule_values, emitLocalInverse,
    OrderedInverseCircuit.emitNativeInverse]

theorem indexedLocalInverse_entry_work_le (localData : LocalInverseData A C)
    (data : InverseListingData A C ↥localData.layout.inputLabels X) (order : CountedIndexOrder n X)
    (mul : X → X → Counted X) (inv : X → Counted X) (right : Bool) (T K E : ℕ)
    (hm : ∀ x y, (mul x y).work ≤ K) (hi : ∀ x, (inv x).work ≤ K) (he : ∀ x, (order.entry x).work ≤ E) :
    ∀ layer ∈ indexedLocalInverse localData data order mul inv right T,
      ∀ i, (layer.entry i).work ≤ E + 2 * K + BinaryWordWork.indexWorkBound layer.size :=
  OrderedInverseCircuit.indexedSchedule_entry_work_le data.rowOrder order mul inv right K E hm hi he _ _ T

end NativeEncoderCompilation

end QLDPCEncoding
