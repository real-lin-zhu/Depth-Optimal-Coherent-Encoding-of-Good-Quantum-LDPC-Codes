import QLDPCEncoding.CongruenceBitCompiler
import QLDPCEncoding.NativeAddressWork

/-!
# Arithmetic work for generating the check and gate lists

The count includes the reversals of the fixed generator list and the
address arithmetic for every emitted check corner and translation gate.
The group tables, the original generator list, and the address formulas
are prepared inputs to this count.
-/

namespace QLDPCEncoding.CongruenceSeed.SLThreeAddress

open BinaryKernelElimination OrderedNativeChecks NativeEncoderCompilation OrderedNativeEncoder

variable {k₀ k₁ m r e f : ℕ} (fixed : FixedFamilyData k₀ k₁ m r e f)

def cacheWithWork {A X : Type} {d : ℕ} (order : Fin d ≃ A)
    (op : A → Counted X) : Counted (A → X) :=
  (fun entries a => entries[(order.symm a).val]) <$> Counted.vector (op ∘ order)

theorem cacheWithWork_value {A X : Type} {d : ℕ} (order : Fin d ≃ A)
    (op : A → Counted X) : (cacheWithWork order op).value = fun a => (op a).value := by
  funext a
  simp [cacheWithWork]

theorem cacheWithWork_work_le {A X : Type} {d : ℕ} (order : Fin d ≃ A)
    (op : A → Counted X) (K : ℕ) (h : ∀ a, (op a).work ≤ K) :
    (cacheWithWork order op).work ≤ d * K := by
  exact Counted.vector_work_le _ _ (fun i => h (order i))

def compileUsingWithAddressWork (t : ℕ) (table : State (fixed.seedCount * 2 ^ (8 * t)))
    (mul : ExtensionAddress table.size t → ExtensionAddress table.size t →
      Counted (ExtensionAddress table.size t))
    (inv : ExtensionAddress table.size t → Counted (ExtensionAddress table.size t))
    (gen : NativeLabel k₀ k₁ m → ExtensionAddress table.size t) :
    Counted (CompilationOutput (NativeLabel k₀ k₁ m) (ExtensionAddress table.size t) r e f) :=
  let addresses := extensionOrdinal table.size t
  let labels := fixed.labelOrder
  let flip := fun p : NativeLabel k₀ k₁ m => (!p.1, p.2)
  let rows := Equiv.refl (Fin r)
  let fibers := finProdFinEquiv.symm.trans (labels.prodCongr addresses)
  let pair := Equiv.prodComm (NativePair k₀ k₁ m) Bool
  let period := familyPeriodExponent t r
  let reversed := cacheWithWork labels (fun a => inv (gen a))
  let x := emitRowsWithWork mul gen gen flip flip labels labels
    (checkOrder rows (Equiv.refl (Fin f)) addresses) (fun h => (h, h))
    fixed.left.localData.check fixed.rightKernel
  let z := emitRowsWithWork mul gen gen flip flip labels labels
    (checkOrder (Equiv.refl (Fin e)) rows addresses) (fun h => (!h, h))
    fixed.leftKernel fixed.right.localData.check
  let left := emitLocalInverseWithWork fixed.left.localData
    (fixed.left.listing labels rows gen) addresses mul inv false (2 ^ period)
  let right := emitLocalInverseWithWork fixed.right.localData
    (fixed.right.listing labels rows reversed.value) addresses mul inv true (2 ^ period)
  ⟨{ xChecks := x.value
     zChecks := z.value
     gates := (emitHadamardsFromLayout fixed.left.localData.layout fixed.right.localData.layout
        labels labels addresses,
       emitCNOTsFromLayout fixed.left.localData.layout fixed.right.localData.layout fibers fibers
         fixed.pairOrder pair fixed.pairOrder pair left.value right.value
         fixed.left.localGates fixed.right.localGates) },
    x.work + z.work + (left.work + right.work) + reversed.work⟩

theorem compileUsingWithAddressWork_value (t : ℕ)
    (table : State (fixed.seedCount * 2 ^ (8 * t)))
    (mul : ExtensionAddress table.size t → ExtensionAddress table.size t →
      Counted (ExtensionAddress table.size t))
    (inv : ExtensionAddress table.size t → Counted (ExtensionAddress table.size t))
    (gen : NativeLabel k₀ k₁ m → ExtensionAddress table.size t) :
    (compileUsingWithAddressWork fixed t table mul inv gen).value =
      compileUsing fixed t table (fun x y => (mul x y).value) (fun x => (inv x).value) gen := by
  simp only [compileUsingWithAddressWork, compileUsing, emitX, emitZ,
    emitLocalInverseWithWork_value, cacheWithWork_value, emitFromLocal, Function.comp_def]
  congr 1 <;> apply emitRowsWithWork_value

private theorem pairCount_pos : 0 < fixed.pairCount := by
  rw [← Fintype.card_fin fixed.pairCount, Fintype.card_congr fixed.pairOrder]
  exact Fintype.card_pos

set_option maxHeartbeats 1200000 in
theorem compileUsingWithAddressWork_work_le (t : ℕ)
    (table : State (fixed.seedCount * 2 ^ (8 * t)))
    (mul : ExtensionAddress table.size t → ExtensionAddress table.size t →
      Counted (ExtensionAddress table.size t))
    (inv : ExtensionAddress table.size t → Counted (ExtensionAddress table.size t))
    (gen : NativeLabel k₀ k₁ m → ExtensionAddress table.size t) (K : ℕ)
    (hm : ∀ x y, (mul x y).work ≤ K) (hi : ∀ x, (inv x).work ≤ K) :
    let out := compileUsingWithAddressWork fixed t table mul inv gen
    let d := 2 * fixed.pairCount
    let n := d * d * 2 ^ (table.size + 8 * t)
    out.work ≤ ((2 * r * f + 2 * e * r + 1) * n + out.value.gates.2.flatten.length) * (2 * K) := by
  let g := 2 ^ (table.size + 8 * t)
  let d := 2 * fixed.pairCount
  let n := d * d * g
  let addresses := extensionOrdinal table.size t
  let labels := fixed.labelOrder
  let flip := fun p : NativeLabel k₀ k₁ m => (!p.1, p.2)
  let rows := Equiv.refl (Fin r)
  let fibers := finProdFinEquiv.symm.trans (labels.prodCongr addresses)
  let pair := Equiv.prodComm (NativePair k₀ k₁ m) Bool
  let period := familyPeriodExponent t r
  let reversed := cacheWithWork labels (fun a => inv (gen a))
  let xOrder := checkOrder rows (Equiv.refl (Fin f)) addresses
  let zOrder := checkOrder (Equiv.refl (Fin e)) rows addresses
  let x := emitRowsWithWork mul gen gen flip flip labels labels xOrder (fun h => (h, h))
    fixed.left.localData.check fixed.rightKernel
  let z := emitRowsWithWork mul gen gen flip flip labels labels zOrder (fun h => (!h, h))
    fixed.leftKernel fixed.right.localData.check
  let left := emitLocalInverseWithWork fixed.left.localData
    (fixed.left.listing labels rows gen) addresses mul inv false (2 ^ period)
  let right := emitLocalInverseWithWork fixed.right.localData
    (fixed.right.listing labels rows reversed.value) addresses mul inv true (2 ^ period)
  let out := compileUsingWithAddressWork fixed t table mul inv gen
  let gateCount := out.value.gates.2.flatten.length
  have hx : x.work ≤ (2 * r * f) * n * (2 * K) := calc
    _ ≤ 2 * (r * (f * g)) * (d * d * (2 * K)) :=
      emitRowsWithWork_work_le mul gen gen flip flip labels labels K hm xOrder _ _ _
    _ = _ := by dsimp only [n]; ring
  have hz : z.work ≤ (2 * e * r) * n * (2 * K) := calc
    _ ≤ 2 * (e * (r * g)) * (d * d * (2 * K)) :=
      emitRowsWithWork_work_le mul gen gen flip flip labels labels K hm zOrder _ _ _
    _ = _ := by dsimp only [n]; ring
  have hL : left.work ≤ left.value.flatten.length * (2 * K) :=
    emitLocalInverseWithWork_work_le fixed.left.localData _ addresses mul inv false _ K hm hi
  have hR : right.work ≤ right.value.flatten.length * (2 * K) :=
    emitLocalInverseWithWork_work_le fixed.right.localData _ addresses mul inv true _ K hm hi
  have hp := pairCount_pos fixed
  have hd : 0 < d := Nat.mul_pos (by decide) hp
  have hGates : left.value.flatten.length + right.value.flatten.length ≤ gateCount := by
    change _ ≤ (emitCNOTsFromLayout fixed.left.localData.layout fixed.right.localData.layout
      fibers fibers fixed.pairOrder pair fixed.pairOrder pair left.value right.value
      fixed.left.localGates fixed.right.localGates).flatten.length
    rw [emitCNOTsFromLayout_gateCount]
    have hl := Nat.le_mul_of_pos_left left.value.flatten.length hd
    have hr := Nat.le_mul_of_pos_left right.value.flatten.length hd
    change 0 < 2 * fixed.pairCount at hd
    dsimp only [d] at hl hr
    omega
  have hg : 0 < g := Nat.pow_pos (by decide)
  have hWidth : d ≤ n := (Nat.le_mul_of_pos_right d hd).trans (Nat.le_mul_of_pos_right _ hg)
  have hRev : reversed.work ≤ n * (2 * K) :=
    (cacheWithWork_work_le labels (fun a => inv (gen a)) K (fun a => hi (gen a))).trans
      (Nat.mul_le_mul hWidth (Nat.le_mul_of_pos_left K (by decide)))
  have hInverse : left.work + right.work ≤ gateCount * (2 * K) := calc
    _ ≤ _ := Nat.add_le_add hL hR
    _ = (left.value.flatten.length + right.value.flatten.length) * (2 * K) :=
      (Nat.add_mul ..).symm
    _ ≤ _ := Nat.mul_le_mul_right _ hGates
  change x.work + z.work + (left.work + right.work) + reversed.work ≤
    ((2 * r * f + 2 * e * r + 1) * n + gateCount) * (2 * K)
  calc
    _ ≤ (2 * r * f) * n * (2 * K) + (2 * e * r) * n * (2 * K) +
        gateCount * (2 * K) + n * (2 * K) :=
      Nat.add_le_add (Nat.add_le_add (Nat.add_le_add hx hz) hInverse) hRev
    _ = _ := by ring

def compileUsingPreparedTablesWithAddressWork (t : ℕ) (table : State (fixed.seedCount * 2 ^ (8 * t)))
    (bits : PackedArithmetic.Tables table.size t) :
    Counted (CompilationOutput (NativeLabel k₀ k₁ m) (ExtensionAddress table.size t) r e f) :=
  let mul := PackedArithmetic.evaluateFromBitsWithWork bits PackedArithmetic.multiplyFormula
  let inv := PackedArithmetic.evaluateFromBitsWithWork bits PackedArithmetic.invertFormula
  compileUsingWithAddressWork fixed t table
    mul (fun x => inv x x)
    (cacheInOrder fixed.labelOrder (familyGeneratorAddress fixed.seedOrder t table k₁ m))

def compileWithAddressWork (t : ℕ) :
    Counted (CompilationOutput (NativeLabel k₀ k₁ m) (fixed.address t) r e f) :=
  let table := familyBasisTable fixed.seedOrder t fixed.seedMatrix
  compileUsingPreparedTablesWithAddressWork fixed t table (PackedArithmetic.buildTables table)

theorem compileWithAddressWork_value (t : ℕ) : (compileWithAddressWork fixed t).value = compile fixed t := by
  rw [← compileWithBitFormulas_eq fixed t]
  simp only [compileWithAddressWork, compileUsingPreparedTablesWithAddressWork,
    compileUsingWithAddressWork_value, compileWithBitFormulas,
    PackedArithmetic.evaluateFromBitsWithWork_multiply_value, PackedArithmetic.evaluateFromBitsWithWork_invert_value]

set_option maxHeartbeats 1200000 in
/-- The total packed arithmetic in the emitted lists has work
at most a constant times the block size times the eighth power of its logarithm. -/
theorem compileWithAddressWork_nearLinear :
    ∃ C : ℕ, ∀ t : ℕ,
      let G := familyGroup fixed.seedMatrix t
      let _ : Fintype G := familyGroupFintype fixed.seedMatrix t
      let A := NativeLabel k₀ k₁ m
      let n := Fintype.card (Face A A G)
      (compileWithAddressWork fixed t).work ≤ C * n * (Nat.log 2 n) ^ 8 := by
  let a := fixed.seedCount
  let k := PackedArithmetic.memoryOperationConstant a
  let c := 2 * r * f + 2 * e * r + 1
  obtain ⟨_, C, hC⟩ := hasLogarithmicCompilationResources fixed
  refine ⟨(c + C) * (2 * k), fun t => ?_⟩
  let G := familyGroup fixed.seedMatrix t
  let : Fintype G := familyGroupFintype fixed.seedMatrix t
  let A := NativeLabel k₀ k₁ m
  let n := Fintype.card (Face A A G)
  let L := Nat.log 2 n
  let K := k * L ^ 7
  let table := familyBasisTable fixed.seedOrder t fixed.seedMatrix
  let bits := PackedArithmetic.buildTables table
  have hm (x y : fixed.address t) :
      (PackedArithmetic.evaluateFromBitsWithWork bits PackedArithmetic.multiplyFormula x y).work ≤ K := by
    rw [PackedArithmetic.evaluateFromBitsWithWork_work]
    exact (compile_address_operation_work fixed t x y).1
  have hi (x : fixed.address t) :
      (PackedArithmetic.evaluateFromBitsWithWork bits PackedArithmetic.invertFormula x x).work ≤ K := by
    rw [PackedArithmetic.evaluateFromBitsWithWork_work]
    exact (compile_address_operation_work fixed t x x).2
  have hWork : (compileWithAddressWork fixed t).work ≤
      (c * n + (compileWithAddressWork fixed t).value.gates.2.flatten.length) * (2 * K) := by
    dsimp only [n]
    rw [compile_block_card]
    exact compileUsingWithAddressWork_work_le fixed t table _ _ _ K hm hi
  rw [compileWithAddressWork_value] at hWork
  have hGate : (compile fixed t).gates.2.flatten.length ≤ C * n * L :=
    (Nat.le_add_left ..).trans (hC t).2
  have hLog : 1 ≤ L := (Nat.pow_pos (by decide : 0 < 2)).trans_le (seed_order_le_log_block fixed t)
  have hCheck : c * n ≤ c * n * L := Nat.le_mul_of_pos_right _ hLog
  change (compileWithAddressWork fixed t).work ≤ (c + C) * (2 * k) * n * L ^ 8
  calc
    _ ≤ _ := hWork
    _ ≤ (c * n * L + C * n * L) * (2 * K) :=
      Nat.mul_le_mul_right _ (Nat.add_le_add hCheck hGate)
    _ = _ := by dsimp only [K]; ring

end QLDPCEncoding.CongruenceSeed.SLThreeAddress
