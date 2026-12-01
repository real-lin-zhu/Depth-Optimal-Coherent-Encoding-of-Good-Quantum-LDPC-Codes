import QLDPCEncoding.InverseLayerScheduleWork
import QLDPCEncoding.NativeIndexedEntries
import QLDPCEncoding.OrderedInverseResources
import QLDPCEncoding.SparseTranslationWork

/-!
# Preparing native inverse descriptors

Normalize the pivot and load translations, schedule the alternating
rounds, and attach the indexed gate readers. The prepared list retains
one reader per instruction.
-/

namespace QLDPCEncoding.NativeEncoderCompilation

open CNOTProgram OrderedInverseCircuit OrderedTranslationTerms
open BinaryWordWork (ordinalReadWork multiplyNatWithWork multiplyNatWithWork_value)

variable {A C X : Type} {n : ℕ} [Fintype A] [Fintype C] [DecidableEq A] [DecidableEq X]

def indexedLocalInverseWithWork (equal : X → X → Counted Bool) (lookupWork : ℕ)
    (localData : LocalInverseData A C) (data : InverseListingData A C ↥localData.layout.inputLabels X)
    (order : CountedIndexOrder n X) (mul : X → X → Counted X) (inv : X → Counted X) (right : Bool) (T : ℕ) :
    Counted (List (IndexedEntries (CNOT (Wires (↥localData.layout.inputLabels × X) (C × X))))) := do
  let U ← shiftedTermsWithWork equal lookupWork data.rowOrder data.rowOrder data.labelOrder
    data.generator localData.flip data.normalizer localData.check
    (localData.localChange.submatrix id localData.layout.second)
  let V ← shiftedTermsWithWork equal lookupWork data.rowOrder data.inputOrder data.labelOrder
    data.generator localData.flip data.normalizer localData.check
    (localData.localChange.submatrix id Subtype.val)
  let instructions ← InverseLayerSchedule.compileWithWork Instruction.load Instruction.bank Instruction.read U V T
  let readSize := multiplyNatWithWork data.rowCount n
  let out := Counted.scan instructions fun instr =>
    ⟨indexedInstructionOfReadSize data.rowOrder order mul inv right readSize.value
      (multiplyNatWithWork_value data.rowCount n) instr, 5⟩
  ⟨out.value, readSize.work + out.work⟩

theorem indexedLocalInverseWithWork_value (equal : X → X → Counted Bool) (lookupWork : ℕ)
    (he : ∀ x y, (equal x y).value = decide (x = y))
    (localData : LocalInverseData A C) (data : InverseListingData A C ↥localData.layout.inputLabels X)
    (order : CountedIndexOrder n X) (mul : X → X → Counted X) (inv : X → Counted X) (right : Bool) (T : ℕ) :
    (indexedLocalInverseWithWork equal lookupWork localData data order mul inv right T).value =
      indexedLocalInverse localData data order mul inv right T := by
  simp only [indexedLocalInverseWithWork, Counted.bind_value, shiftedTermsWithWork_value equal lookupWork he,
    InverseLayerSchedule.compileWithWork_value, Counted.scan_value, indexedInstructionOfReadSize_eq,
    indexedLocalInverse, indexedSchedule, schedule]

theorem indexedLocalInverseWithWork_work_le (equal : X → X → Counted Bool) (lookupWork : ℕ)
    (he : ∀ x y, (equal x y).value = decide (x = y))
    (localData : LocalInverseData A C) (data : InverseListingData A C ↥localData.layout.inputLabels X)
    (order : CountedIndexOrder n X) (mul : X → X → Counted X) (inv : X → Counted X) (right : Bool) (T K : ℕ)
    (hEq : ∀ x y, (equal x y).work ≤ K) (hLookup : lookupWork ≤ K) (hWeight : 10 * data.rowCount + 4 ≤ K) :
    let a := data.labelCount
    let c := data.rowCount
    let i := data.inputCount
    (indexedLocalInverseWithWork equal lookupWork localData data order mul inv right T).work ≤
      (sparseTermWorkFactor a c c + sparseTermWorkFactor a c i) * (2 * K + 10) +
        (60 * (T + 1) * (c * c * a + c * i * a + 1) + (T + 1) * ordinalReadWork 0 T) +
          (multiplyNatWithWork c n).work := by
  let a := data.labelCount
  let c := data.rowCount
  let i := data.inputCount
  let pivot := localData.localChange.submatrix id localData.layout.second
  let load : Matrix A ↥localData.layout.inputLabels Bit := localData.localChange.submatrix id Subtype.val
  let U := shiftedTermsWithWork equal lookupWork data.rowOrder data.rowOrder data.labelOrder
    data.generator localData.flip data.normalizer localData.check pivot
  let V := shiftedTermsWithWork equal lookupWork data.rowOrder data.inputOrder data.labelOrder
    data.generator localData.flip data.normalizer localData.check load
  let descriptors := InverseLayerSchedule.compileWithWork Instruction.load Instruction.bank Instruction.read
    U.value V.value T
  let wrap (d : Instruction ↥localData.layout.inputLabels C X) :=
    (⟨indexedInstructionOfReadSize data.rowOrder order mul inv right (multiplyNatWithWork c n).value
      (multiplyNatWithWork_value c n) d, 5⟩ :
      Counted (IndexedEntries (CNOT (Wires (↥localData.layout.inputLabels × X) (C × X)))))
  have hu : U.work ≤ sparseTermWorkFactor a c c * (2 * K + 10) :=
    shiftedTermsWithWork_work_le equal lookupWork he data.rowOrder data.rowOrder data.labelOrder
      data.generator localData.flip data.normalizer localData.check pivot K hEq hLookup hWeight
  have hv : V.work ≤ sparseTermWorkFactor a c i * (2 * K + 10) :=
    shiftedTermsWithWork_work_le equal lookupWork he data.rowOrder data.inputOrder data.labelOrder
      data.generator localData.flip data.normalizer localData.check load K hEq hLookup hWeight
  have hU : U.value.length ≤ c * c * a := by
    dsimp only [U]
    rw [shiftedTermsWithWork_value equal lookupWork he]
    exact length_shiftedTerms_le _ _ _ _ _ _ _ _
  have hV : V.value.length ≤ c * i * a := by
    dsimp only [V]
    rw [shiftedTermsWithWork_value equal lookupWork he]
    exact length_shiftedTerms_le _ _ _ _ _ _ _ _
  let cursorWork := (T + 1) * ordinalReadWork 0 T
  have hd : descriptors.work ≤ 40 * (T + 1) * (U.value.length + V.value.length + 1) + cursorWork :=
    InverseLayerSchedule.compileWithWork_work_le _ _ _ _ _ _
  have hlen : descriptors.value.length = 4 * T * U.value.length + 2 * V.value.length + 2 := by
    exact (congrArg List.length (InverseLayerSchedule.compileWithWork_value
      Instruction.load Instruction.bank Instruction.read U.value V.value T)).trans
        (length_schedule U.value V.value T)
  have hwrap : (Counted.scan descriptors.value wrap).work ≤ 20 * (T + 1) * (U.value.length + V.value.length + 1) := calc
    _ ≤ descriptors.value.length * 5 := Counted.scan_work_le _ _ _ (fun d _ => Nat.le_refl _)
    _ = (4 * T * U.value.length + 2 * V.value.length + 2) * 5 := by rw [hlen]
    _ ≤ _ := by nlinarith [Nat.zero_le (T * V.value.length)]
  have hdesc : descriptors.work + (Counted.scan descriptors.value wrap).work ≤
      60 * (T + 1) * (c * c * a + c * i * a + 1) + cursorWork := calc
    _ ≤ 40 * (T + 1) * (U.value.length + V.value.length + 1) + cursorWork +
        20 * (T + 1) * (U.value.length + V.value.length + 1) := Nat.add_le_add hd hwrap
    _ = 60 * (T + 1) * (U.value.length + V.value.length + 1) + cursorWork := by ring
    _ ≤ _ := Nat.add_le_add_right (Nat.mul_le_mul_left _
      (Nat.add_le_add_right (Nat.add_le_add hU hV) _)) _
  change U.work + (V.work + (descriptors.work +
    ((multiplyNatWithWork c n).work + (Counted.scan descriptors.value wrap).work))) ≤ _
  calc
    _ = U.work + V.work + (descriptors.work + (Counted.scan descriptors.value wrap).work) +
        (multiplyNatWithWork c n).work := by ac_rfl
    _ ≤ sparseTermWorkFactor a c c * (2 * K + 10) + sparseTermWorkFactor a c i * (2 * K + 10) +
        (60 * (T + 1) * (c * c * a + c * i * a + 1) + cursorWork) + (multiplyNatWithWork c n).work :=
      Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add hu hv) hdesc) _
    _ = _ := by rw [Nat.add_mul]

theorem indexedLocalInverseWithWork_length_le (equal : X → X → Counted Bool) (lookupWork : ℕ)
    (he : ∀ x y, (equal x y).value = decide (x = y))
    (localData : LocalInverseData A C) (data : InverseListingData A C ↥localData.layout.inputLabels X)
    (order : CountedIndexOrder n X) (mul : X → X → Counted X) (inv : X → Counted X) (right : Bool) (T : ℕ) :
    let a := data.labelCount
    let c := data.rowCount
    let i := data.inputCount
    (indexedLocalInverseWithWork equal lookupWork localData data order mul inv right T).value.length ≤
      4 * (T + 1) * (c * c * a + c * i * a + 1) := by
  dsimp only
  rw [indexedLocalInverseWithWork_value equal lookupWork he]
  simp only [indexedLocalInverse, indexedSchedule, List.length_map, length_schedule]
  have hu := length_shiftedTerms_le data.rowOrder data.rowOrder data.labelOrder data.generator localData.flip
    data.normalizer localData.check (localData.localChange.submatrix id localData.layout.second)
  have hv := length_shiftedTerms_le data.rowOrder data.inputOrder data.labelOrder data.generator localData.flip
    data.normalizer localData.check (localData.localChange.submatrix id Subtype.val)
  exact (Nat.add_le_add_right (Nat.add_le_add (Nat.mul_le_mul_left _ hu) (Nat.mul_le_mul_left _ hv)) 2).trans
    (by nlinarith [Nat.zero_le (T * (data.rowCount * data.inputCount * data.labelCount))])

theorem indexedLocalInverseWithWork_layer_size_le (equal : X → X → Counted Bool) (lookupWork : ℕ)
    (he : ∀ x y, (equal x y).value = decide (x = y))
    (localData : LocalInverseData A C) (data : InverseListingData A C ↥localData.layout.inputLabels X)
    (order : CountedIndexOrder n X) (mul : X → X → Counted X) (inv : X → Counted X) (right : Bool) (T : ℕ) :
    ∀ layer ∈ (indexedLocalInverseWithWork equal lookupWork localData data order mul inv right T).value,
      layer.size ≤ (data.rowCount + 1) * n := by
  rw [indexedLocalInverseWithWork_value equal lookupWork he]
  intro layer hl
  obtain ⟨instr, _, rfl⟩ := List.mem_map.mp hl
  exact indexedInstruction_size_le data.rowOrder order mul inv right instr

end QLDPCEncoding.NativeEncoderCompilation
