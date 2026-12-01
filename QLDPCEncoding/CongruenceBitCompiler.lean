import QLDPCEncoding.BinaryEliminationWork
import QLDPCEncoding.CongruenceCompilerResources
import QLDPCEncoding.CongruencePackedMemory
import QLDPCEncoding.Counted
import Init.Data.BitVec.Lemmas

/-!
# Using binary address formulas in the check and circuit generator

The arithmetic tables and formulas are computed once per level. A call
evaluates the formulas on the two input addresses and the stored bits
using sequential reads.
The resulting compiler emits the same lists as the reference compiler.
-/

namespace QLDPCEncoding.CongruenceSeed.SLThreeAddress

open BinaryKernelElimination

namespace PackedArithmetic

variable {a k t : ℕ}

private def packOrdinal (bits : Fin (8 * t) → Bit) : Ordinal t :=
  let bs := (List.finRange (8 * t)).map (fun i => decide (bits i = 1))
  ((BitVec.ofBoolListLE bs).cast (by simp [bs])).toFin

private theorem ordinalBits_packOrdinal (bits : Fin (8 * t) → Bit) :
    ordinalBits (packOrdinal bits) = bits := by
  funext i
  let bs := (List.finRange (8 * t)).map (fun j => decide (bits j = 1))
  have hi : i.val < bs.length := by simp [bs]
  have hbit : (packOrdinal bits).val.testBit i.val = decide (bits i = 1) := by
    change ((BitVec.ofBoolListLE bs).cast _).getLsbD i.val = _
    rw [BitVec.getLsbD_cast, BitVec.getLsbD_ofBoolListLE, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem hi]
    simp [bs]
  have hval : ∀ x : Bit, (if decide (x = 1) then (1 : Bit) else 0) = x := by decide
  rw [ordinalBits, hbit]
  exact hval (bits i)

def addressFromBits (bits : AddressBit k t → Bit) : ExtensionAddress k t :=
  (Vector.ofFn (fun i => bits (.inl i)), packOrdinal (fun j => bits (.inr j)))

theorem addressBits_fromBits (bits : AddressBit k t → Bit) :
    addressBits (addressFromBits bits) = bits := by
  funext i
  cases i with
  | inl j => simp [addressBits, addressFromBits, word]
  | inr j => exact congrFun (ordinalBits_packOrdinal (fun j => bits (.inr j))) j

private def cache {U : Type} (f : AddressBit k t → U) : AddressBit k t → U :=
  let dual := Vector.ofFn (fun i : Fin k => f (.inl i))
  let seed := Vector.ofFn (fun i : Fin (8 * t) => f (.inr i))
  Sum.elim (fun i : Fin k => dual[i.val]) (fun i : Fin (8 * t) => seed[i.val])

private theorem cache_eq {U : Type} (f : AddressBit k t → U) : cache f = f := by
  funext i
  cases i <;> simp [cache]

def multiplyFromBits (tables : Tables k t) : ExtensionAddress k t → ExtensionAddress k t → ExtensionAddress k t :=
  let formulas := cache (multiplyFormula (k := k) (t := t))
  fun x y =>
    let memory := bitMemory tables x y
    addressFromBits (fun i => (evalInMemory memory (formulas i)).1)

def invertFromBits (tables : Tables k t) : ExtensionAddress k t → ExtensionAddress k t :=
  let formulas := cache (invertFormula (k := k) (t := t))
  fun x =>
    let memory := bitMemory tables x x
    addressFromBits (fun i => (evalInMemory memory (formulas i)).1)

/-- Evaluate the stored formulas on one prepared operand memory. -/
def evaluatePreparedFromBitsWithWork (tables : Tables k t)
    (operation : AddressBit k t → BinaryFormula (Input k t)) :
    ExtensionAddress k t → ExtensionAddress k t → Counted (ExtensionAddress k t) :=
  evaluateMemoryOperationWithWork tables operation

/-- Store the formulas supplied as a function, then evaluate them on demand. -/
def evaluateFromBitsWithWork (tables : Tables k t)
    (operation : AddressBit k t → BinaryFormula (Input k t)) :
    ExtensionAddress k t → ExtensionAddress k t → Counted (ExtensionAddress k t) :=
  evaluatePreparedFromBitsWithWork tables (cache operation)

theorem evaluatePreparedFromBitsWithWork_eq (tables : Tables k t)
    (operation : AddressBit k t → BinaryFormula (Input k t)) :
    evaluatePreparedFromBitsWithWork tables operation = evaluateFromBitsWithWork tables operation := by
  simp only [evaluateFromBitsWithWork, cache_eq]

theorem evaluateFromBitsWithWork_work (tables : Tables k t)
    (operation : AddressBit k t → BinaryFormula (Input k t)) (x y : ExtensionAddress k t) :
    (evaluateFromBitsWithWork tables operation x y).work = memoryOperationWork tables x y operation := by
  simp only [evaluateFromBitsWithWork, evaluatePreparedFromBitsWithWork, cache_eq,
    memoryOperationWork]

theorem evaluateFromBitsWithWork_multiply_value (tables : Tables k t) (x y : ExtensionAddress k t) :
    (evaluateFromBitsWithWork tables multiplyFormula x y).value = multiplyFromBits tables x y := by
  apply addressBits_injective
  simp only [evaluateFromBitsWithWork, evaluatePreparedFromBitsWithWork, multiplyFromBits, cache_eq,
    addressBits_evaluateMemoryOperationWithWork, addressBits_fromBits, evalFromMemory]

theorem evaluateFromBitsWithWork_invert_value (tables : Tables k t) (x : ExtensionAddress k t) :
    (evaluateFromBitsWithWork tables invertFormula x x).value = invertFromBits tables x := by
  apply addressBits_injective
  simp only [evaluateFromBitsWithWork, evaluatePreparedFromBitsWithWork, invertFromBits, cache_eq,
    addressBits_evaluateMemoryOperationWithWork, addressBits_fromBits, evalFromMemory]

theorem multiplyFromBits_eq (data : State (a * 2 ^ (8 * t))) (x y : ExtensionAddress data.size t) :
    multiplyFromBits (buildTables data) x y = multiplyExtension data x y := by
  apply addressBits_injective
  simp only [multiplyFromBits, cache_eq, addressBits_fromBits]
  exact funext (evalMemory_multiply data x y)

theorem invertFromBits_eq (data : State (a * 2 ^ (8 * t))) (x : ExtensionAddress data.size t) :
    invertFromBits (buildTables data) x = invertExtension data x := by
  apply addressBits_injective
  simp only [invertFromBits, cache_eq, addressBits_fromBits]
  exact funext (evalMemory_invert data x)

end PackedArithmetic

variable {k₀ k₁ m r e f : ℕ} (fixed : FixedFamilyData k₀ k₁ m r e f)

def cacheInOrder {A B : Type} {n : ℕ} (order : Fin n ≃ A) (f : A → B) : A → B :=
  let entries := Vector.ofFn (fun i => f (order i))
  fun a => entries[(order.symm a).val]

theorem cacheInOrder_eq {A B : Type} {n : ℕ} (order : Fin n ≃ A) (f : A → B) :
    cacheInOrder order f = f := by
  funext a
  simp [cacheInOrder]

def compileWithBitFormulas (t : ℕ) : CompilationOutput (NativeLabel k₀ k₁ m) (fixed.address t) r e f :=
  let table := familyBasisTable fixed.seedOrder t fixed.seedMatrix
  let bits := PackedArithmetic.buildTables table
  compileUsing fixed t table (PackedArithmetic.multiplyFromBits bits) (PackedArithmetic.invertFromBits bits)
    (cacheInOrder fixed.labelOrder (familyGeneratorAddress fixed.seedOrder t table k₁ m))

theorem compileWithBitFormulas_eq (t : ℕ) : compileWithBitFormulas fixed t = compile fixed t := by
  let table := familyBasisTable fixed.seedOrder t fixed.seedMatrix
  have hmul : PackedArithmetic.multiplyFromBits (PackedArithmetic.buildTables table) = multiplyExtension table :=
    funext fun x => funext (PackedArithmetic.multiplyFromBits_eq table x)
  have hinv : PackedArithmetic.invertFromBits (PackedArithmetic.buildTables table) = invertExtension table :=
    funext (PackedArithmetic.invertFromBits_eq table)
  simp only [compileWithBitFormulas, compile, cacheInOrder_eq]
  rw [hmul, hinv]

theorem seed_order_le_log_block (t : ℕ) :
    let G := familyGroup fixed.seedMatrix t
    let _ : Fintype G := familyGroupFintype fixed.seedMatrix t
    let A := NativeLabel k₀ k₁ m
    2 ^ (8 * t) ≤ Nat.log 2 (Fintype.card (Face A A G)) := by
  let table := familyBasisTable fixed.seedOrder t fixed.seedMatrix
  let d := 2 * fixed.pairCount
  let g := 2 ^ (table.size + 8 * t)
  have hd : 0 < d := by
    have h := Fintype.card_congr fixed.labelOrder
    rw [Fintype.card_fin] at h
    change 0 < 2 * fixed.pairCount
    rw [h]
    exact Fintype.card_pos
  have hg : g ≤ d * d * g := Nat.le_mul_of_pos_left g (Nat.mul_pos hd hd)
  dsimp only
  rw [compile_block_card]
  exact (seed_order_le_log_address_count fixed t).trans (Nat.log_monotone hg)

/-- The binary arithmetic used in the generator has polylogarithmic work
per address operation after preprocessing when reads are counted as one step. -/
theorem compile_address_work (t : ℕ) :
    let table := familyBasisTable fixed.seedOrder t fixed.seedMatrix
    let G := familyGroup fixed.seedMatrix t
    let _ : Fintype G := familyGroupFintype fixed.seedMatrix t
    let A := NativeLabel k₀ k₁ m
    let n := Fintype.card (Face A A G)
    let bound := (fixed.seedCount + 1) * (21 + 14 * fixed.seedCount) * (Nat.log 2 n) ^ 4
    PackedArithmetic.outputWork (PackedArithmetic.multiplyFormula (k := table.size) (t := t)) ≤ bound ∧
    PackedArithmetic.outputWork (PackedArithmetic.invertFormula (k := table.size) (t := t)) ≤ bound := by
  let table := familyBasisTable fixed.seedOrder t fixed.seedMatrix
  let a := fixed.seedCount
  have hsize : table.size ≤ a * 2 ^ (8 * t) := kernelColumns_size_le _
  have hscale := Nat.mul_le_mul_left ((a + 1) * (21 + 14 * a))
    (Nat.pow_le_pow_left (seed_order_le_log_block fixed t) 4)
  obtain ⟨hm, hi⟩ := PackedArithmetic.addressOperationWork_polynomial hsize
  exact ⟨hm.trans hscale, hi.trans hscale⟩

/-- The sequential arithmetic evaluation on prepared memory also has a
polylogarithmic work bound in the number of qubits. -/
theorem compile_address_scan_work (t : ℕ) (x y : fixed.address t) :
    let table := familyBasisTable fixed.seedOrder t fixed.seedMatrix
    let G := familyGroup fixed.seedMatrix t
    let _ : Fintype G := familyGroupFintype fixed.seedMatrix t
    let A := NativeLabel k₀ k₁ m
    let n := Fintype.card (Face A A G)
    let a := fixed.seedCount
    let bound := PackedArithmetic.memoryScanConstant a * (Nat.log 2 n) ^ 7
    PackedArithmetic.memoryOutputWork (PackedArithmetic.buildTables table) x y
      PackedArithmetic.multiplyFormula ≤ bound ∧
    PackedArithmetic.memoryOutputWork (PackedArithmetic.buildTables table) x x
      PackedArithmetic.invertFormula ≤ bound := by
  let table := familyBasisTable fixed.seedOrder t fixed.seedMatrix
  let a := fixed.seedCount
  have hsize : table.size ≤ a * 2 ^ (8 * t) := kernelColumns_size_le _
  have hscale := Nat.mul_le_mul_left (PackedArithmetic.memoryScanConstant a)
    (Nat.pow_le_pow_left (seed_order_le_log_block fixed t) 7)
  obtain ⟨hm, hi⟩ := PackedArithmetic.memoryAddressWork_polynomial hsize
    (PackedArithmetic.buildTables table) x y
  exact ⟨hm.trans hscale, hi.trans hscale⟩

theorem compile_address_operation_work (t : ℕ) (x y : fixed.address t) :
    let table := familyBasisTable fixed.seedOrder t fixed.seedMatrix
    let G := familyGroup fixed.seedMatrix t
    let _ : Fintype G := familyGroupFintype fixed.seedMatrix t
    let A := NativeLabel k₀ k₁ m
    let n := Fintype.card (Face A A G)
    let bound := PackedArithmetic.memoryOperationConstant fixed.seedCount * (Nat.log 2 n) ^ 7
    PackedArithmetic.memoryOperationWork (PackedArithmetic.buildTables table) x y
      PackedArithmetic.multiplyFormula ≤ bound ∧
    PackedArithmetic.memoryOperationWork (PackedArithmetic.buildTables table) x x
      PackedArithmetic.invertFormula ≤ bound := by
  let table := familyBasisTable fixed.seedOrder t fixed.seedMatrix
  let bits := PackedArithmetic.buildTables table
  obtain ⟨hm, hi⟩ := PackedArithmetic.memoryOperationWork_polynomial (kernelColumns_size_le _) bits x y
  have hs := Nat.mul_le_mul_left (PackedArithmetic.memoryOperationConstant fixed.seedCount)
    (Nat.pow_le_pow_left (seed_order_le_log_block fixed t) 7)
  exact ⟨hm.trans hs, hi.trans hs⟩

private abbrev seedCheckCount (k₀ : ℕ) := 64 * Fintype.card SLThreeLazyLabel ^ (2 ^ k₀)

/-- Run the counted binary elimination on the seed check table. -/
def seedEliminationWithWork (t : ℕ) : State (fixed.seedCount * 2 ^ (8 * t)) × ℕ :=
  let generators := amplifiedSeedAddress t k₀ ∘ fixed.seedOrder
  let matrix : Matrix (Fin (seedCheckCount k₀)) (Fin fixed.seedCount) Bit :=
    fixed.seedMatrix.submatrix id fixed.seedOrder
  reduceWithWork (checkRows generators matrix) (initial _)

theorem seedElimination_binary_work (t : ℕ) :
    let output := seedEliminationWithWork fixed t
    let a := fixed.seedCount
    let h := 2 ^ (8 * t)
    output.1 = familyBasisTable fixed.seedOrder t fixed.seedMatrix ∧
      output.2 ≤ 2 * seedCheckCount k₀ * a * (10 * a + 4) * h ^ 3 := by
  let h := 2 ^ (8 * t)
  let a := fixed.seedCount
  let c := seedCheckCount k₀
  let generators := amplifiedSeedAddress t k₀ ∘ fixed.seedOrder
  let matrix : Matrix (Fin c) (Fin a) Bit := fixed.seedMatrix.submatrix id fixed.seedOrder
  let rows := checkRows generators matrix
  have hRows : rows.length = 2 * (c * h) := by
    simp [rows, checkRows, h]
  have hp : 0 < h := Nat.pow_pos (by decide)
  obtain ⟨he, hw⟩ := kernelColumns_binary_work rows
  refine ⟨he, ?_⟩
  calc
    _ ≤ 2 * (c * h) * ((a * h) * (10 * (a * h) + 4)) := by
      rw [hRows] at hw
      exact hw
    _ ≤ 2 * (c * h) * ((a * h) * (10 * (a * h) + 4 * h)) := Nat.mul_le_mul_left _
      (Nat.mul_le_mul_left _ (Nat.add_le_add_left (Nat.le_mul_of_pos_right _ hp) _))
    _ = _ := by ring

end QLDPCEncoding.CongruenceSeed.SLThreeAddress
