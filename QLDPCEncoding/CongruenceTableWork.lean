import QLDPCEncoding.CongruencePackedMemory
import QLDPCEncoding.CongruenceSeedBitWork
import QLDPCEncoding.CongruenceSeedSizes

/-!
# Building the packed arithmetic tables

Seed multiplication and inversion use counted binary residue formulas.
Each action table translates its free edges once before reading the
basis columns. Binary cursors fill the tables, and packed scans read
the stored columns and their bits in order.
-/

namespace QLDPCEncoding.CongruenceSeed.SLThreeAddress.PackedArithmetic

open BinaryKernelElimination BinaryWordWork

variable {a t : ℕ}

private abbrev hOrder (t : ℕ) := 2 ^ (8 * t)

/-- Coefficient for enumerating at most `a * h` records at seed order `h`. -/
private def tableScale (a C : ℕ) : ℕ := (a + 1) * (C + 2000 * (a + 1) ^ 2)

private theorem seedSize_succ_le {size a h : ℕ} (hp : 0 < h) (hs : size ≤ a * h) :
    size + 1 ≤ (a + 1) * h := by
  rw [Nat.add_mul, Nat.one_mul]
  exact Nat.add_le_add hs hp

private theorem seedSize_power_le {size a h : ℕ} (hp : 0 < h) (hs : size ≤ a * h) (p : ℕ) :
    (size + 1) ^ p ≤ (a + 1) ^ p * h ^ p := by
  rw [← Nat.mul_pow]
  exact Nat.pow_le_pow_left (seedSize_succ_le hp hs) p

private theorem raiseSeedWork {work C h i j : ℕ} (hp : 0 < h) (hij : i ≤ j) (hw : work ≤ C * h ^ i) :
    work ≤ C * h ^ j :=
  hw.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hp hij))

private theorem tableScale_le {size a h K C p : ℕ} (hp : 0 < h) (hs : size ≤ a * h)
    (hj : 2 ≤ p) (hK : K ≤ C * h ^ p) :
    (size + 1) * (K + Counted.tableControlWork size) ≤ tableScale a C * h ^ (p + 1) := by
  have hc : Counted.tableControlWork size ≤ (2000 * (a + 1) ^ 2) * h ^ p := by
    apply raiseSeedWork hp hj
    rw [Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ (seedSize_power_le hp hs 2)
  calc
    _ ≤ ((a + 1) * h) * (C * h ^ p + (2000 * (a + 1) ^ 2) * h ^ p) :=
      Nat.mul_le_mul (seedSize_succ_le hp hs) (Nat.add_le_add hK hc)
    _ = _ := by unfold tableScale; rw [Nat.pow_succ]; ring

private def writeOrdinal (x : Ordinal t) : Counted (Word (8 * t)) :=
  Counted.vectorOfFnWithWork fun j => ⟨ordinalBits x j, 4 * (8 * t + 1)⟩

private theorem writeOrdinal_value (x : Ordinal t) : (writeOrdinal x).value = Vector.ofFn (ordinalBits x) :=
  Counted.vectorOfFnWithWork_value _

private theorem writeOrdinal_polynomial (x : Ordinal t) : (writeOrdinal x).work ≤ tableScale 1 8 * (hOrder t) ^ 3 := by
  let h := hOrder t
  have hp : 0 < h := Nat.pow_pos (by decide)
  have hw : 8 * t ≤ 1 * h := by simpa only [Nat.one_mul] using (Nat.lt_two_pow_self (n := 8 * t)).le
  have hBit : 4 * (8 * t + 1) ≤ 8 * h ^ 2 := calc
    _ ≤ 4 * ((1 + 1) * h) := Nat.mul_le_mul_left _ (seedSize_succ_le hp hw)
    _ = 8 * h := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.le_self_pow (by decide) _)
  unfold writeOrdinal
  exact (Counted.vectorOfFnWithWork_work_le _ _ (fun _ => Nat.le_refl (4 * (8 * t + 1)))).trans
    (tableScale_le hp hw (by decide : 2 ≤ 2) hBit)

private def basisColumnWithWork (sizes : SeedSizes a t) (data : State (a * hOrder t))
    (i : Fin data.size) : Counted (List Bit) :=
  Counted.listOfFnUsingSizeWithWork sizes.edges sizes.edges_reference fun j =>
    ⟨word data.columns[i.val] j, 6 * (data.size + sizes.edges + 1)⟩

private theorem basisColumnWithWork_value (sizes : SeedSizes a t) (data : State (a * hOrder t)) (i : Fin data.size) :
    (basisColumnWithWork sizes data i).value = data.columns[i.val].toList := by
  have h := congrArg (fun col : Word (a * hOrder t) => col.toList)
    (Vector.ofFn_getElem (xs := data.columns[i.val]))
  simpa only [basisColumnWithWork, Counted.listOfFnUsingSizeWithWork_eq,
    Counted.listOfFnWithWork_value, word, Vector.toList_ofFn] using h

private def columnMemory (data : State (a * hOrder t)) : List (List Bit) :=
  List.ofFn fun i : Fin data.size => data.columns[i.val].toList

private def columnMemoryWithWork (sizes : SeedSizes a t) (data : State (a * hOrder t)) : Counted (List (List Bit)) :=
  Counted.listOfFnWithWork (basisColumnWithWork sizes data)

private theorem columnMemoryWithWork_value (sizes : SeedSizes a t) (data : State (a * hOrder t)) :
    (columnMemoryWithWork sizes data).value = columnMemory data := by
  simp only [columnMemoryWithWork, Counted.listOfFnWithWork_value, basisColumnWithWork_value, columnMemory]

private def columnMemoryConstant (a : ℕ) : ℕ := tableScale a (tableScale a (12 * (a + 1)))

private theorem columnMemoryWithWork_polynomial (sizes : SeedSizes a t) (data : State (a * hOrder t))
    (hk : data.size ≤ a * hOrder t) :
    (columnMemoryWithWork sizes data).work ≤ columnMemoryConstant a * (hOrder t) ^ 4 := by
  let h := hOrder t
  have hp : 0 < h := Nat.pow_pos (by decide)
  have hBit : 6 * (data.size + a * h + 1) ≤ (12 * (a + 1)) * h ^ 2 := calc
    _ ≤ 6 * ((a + 1) * h + (a + 1) * h) := Nat.mul_le_mul_left _
      (by have hcap := seedSize_succ_le (a := a) hp hk
          have hwidth := seedSize_succ_le (a := a) hp (Nat.le_refl (a * h))
          omega)
    _ = (12 * (a + 1)) * h := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.le_self_pow (by decide) _)
  have hCol (i : Fin data.size) : (basisColumnWithWork sizes data i).work ≤ tableScale a (12 * (a + 1)) * h ^ 3 := by
    simp only [basisColumnWithWork, Counted.listOfFnUsingSizeWithWork_eq, sizes.edges_reference]
    exact (Counted.listOfFnWithWork_work_le _ _ (fun _ => Nat.le_refl (6 * (data.size + a * h + 1)))).trans
      (tableScale_le hp (Nat.le_refl (a * h)) (by decide : 2 ≤ 2) hBit)
  unfold columnMemoryWithWork
  exact (Counted.listOfFnWithWork_work_le _ _ hCol).trans
    (tableScale_le hp hk (by decide : 2 ≤ 3) (Nat.le_refl (tableScale a (12 * (a + 1)) * h ^ 3)))

private theorem columnMemory_lookup (data : State (a * hOrder t)) (i : Fin data.size) :
    (columnMemory data)[i.val]? = some data.columns[i.val].toList := by
  have hi : i.val < (columnMemory data).length := by simpa only [columnMemory, List.length_ofFn] using i.isLt
  rw [List.getElem?_eq_getElem hi]
  simp only [columnMemory, List.getElem_ofFn]

private def columnRead (sizes : SeedSizes a t) (data : State (a * hOrder t)) (memory : List (List Bit))
    (i : Fin data.size) (j : Fin (a * hOrder t)) : Counted Bit := do
  let col ← IndexedEntries.readFiniteListWithWork memory i
  match col with
  | none => ⟨0, 1⟩
  | some xs =>
    let bit := IndexedEntries.readFiniteListWithWork xs (j.cast sizes.edges_reference.symm)
    ⟨bit.value.getD 0, bit.work + 2⟩

private theorem columnRead_value (sizes : SeedSizes a t) (data : State (a * hOrder t))
    (i : Fin data.size) (j : Fin (a * hOrder t)) :
    (columnRead sizes data (columnMemory data) i j).value = word data.columns[i.val] j := by
  have h : j.val < data.columns[i.val].toList.length := by simpa only [Vector.length_toList] using j.isLt
  simp only [columnRead, Counted.bind_value, IndexedEntries.readFiniteListWithWork_value, Fin.val_cast,
    columnMemory_lookup, List.getElem?_eq_getElem h, Option.getD_some, word]
  rfl

private def basisReadConstant (a : ℕ) : ℕ := 100 * (a + 1) ^ 2 + 2

private theorem columnRead_polynomial (sizes : SeedSizes a t) (data : State (a * hOrder t))
    (hk : data.size ≤ a * hOrder t)
    (i : Fin data.size) (j : Fin (a * hOrder t)) :
    (columnRead sizes data (columnMemory data) i j).work ≤ basisReadConstant a * (hOrder t) ^ 2 := by
  let h := hOrder t
  have hp : 0 < h := Nat.pow_pos (by decide)
  have hLen : (columnMemory data).length = data.size := List.length_ofFn
  have hi := IndexedEntries.readFiniteListWithWork_work_le (columnMemory data) i hLen
  have hj : (IndexedEntries.readFiniteListWithWork data.columns[i.val].toList
      (j.cast sizes.edges_reference.symm)).work ≤ 50 * (a * h + 1) ^ 2 := calc
    _ ≤ 50 * (sizes.edges + 1) ^ 2 := IndexedEntries.readFiniteListWithWork_work_le _ _
      (Vector.length_toList.trans sizes.edges_reference.symm)
    _ = _ := by rw [sizes.edges_reference]
  simp only [columnRead, Counted.bind_work, IndexedEntries.readFiniteListWithWork_value, columnMemory_lookup]
  calc
    _ ≤ 50 * (data.size + 1) ^ 2 + (50 * (a * h + 1) ^ 2 + 2) :=
      Nat.add_le_add hi (Nat.add_le_add_right hj 2)
    _ ≤ 50 * ((a + 1) ^ 2 * h ^ 2) + (50 * ((a + 1) ^ 2 * h ^ 2) + 2 * h ^ 2) :=
      Nat.add_le_add (Nat.mul_le_mul_left _ (seedSize_power_le hp hk 2))
        (Nat.add_le_add (Nat.mul_le_mul_left _ (seedSize_power_le hp (Nat.le_refl (a * h)) 2))
          (Nat.le_mul_of_pos_right _ (Nat.pow_pos hp)))
    _ = _ := by unfold basisReadConstant; ring

private def prepareBasisEvaluationUsingSizesWithWork (sizes : SeedSizes a t) (data : State (a * hOrder t)) :
    Counted (Fin a × Ordinal t → Counted (Word data.size)) :=
  let memory := columnMemoryWithWork sizes data
  let evaluate (e : Fin a × Ordinal t) : Counted (Word data.size) := do
    let j ← sizes.joinEdgeWithWork e.1 e.2
    Counted.vectorOfFnWithWork (fun i => columnRead sizes data memory.value i j)
  ⟨evaluate, memory.work⟩

/-- Prepare a sequential copy of the basis columns for reading edge evaluations. -/
def prepareBasisEvaluationWithWork (data : State (a * hOrder t)) :
    Counted (Fin a × Ordinal t → Counted (Word data.size)) := do
  let sizes ← SeedSizes.prepareWithWork a t
  prepareBasisEvaluationUsingSizesWithWork sizes data

theorem prepareBasisEvaluationWithWork_value (data : State (a * hOrder t)) (e : Fin a × Ordinal t) :
    ((prepareBasisEvaluationWithWork data).value e).value = evaluationAddress data e := by
  simp only [prepareBasisEvaluationWithWork, prepareBasisEvaluationUsingSizesWithWork, SeedSizes.joinEdgeWithWork_eq,
    Counted.bind_value, Counted.vectorOfFnWithWork_value,
    columnMemoryWithWork_value, joinMeasuredWithWork_value, columnRead_value, evaluationAddress]
  rfl

/-- Coefficient for preparing the shared sizes and copying the basis columns. -/
def basisMemoryConstant (a : ℕ) : ℕ := SeedSizes.workConstant a + columnMemoryConstant a

theorem prepareBasisEvaluationWithWork_work_le (data : State (a * hOrder t)) (hk : data.size ≤ a * hOrder t) :
    (prepareBasisEvaluationWithWork (t := t) data).work ≤ basisMemoryConstant a * (hOrder t) ^ 4 := by
  have hs := raiseSeedWork (Nat.pow_pos (by decide : 0 < 2)) (by decide : 3 ≤ 4)
    (SeedSizes.prepareWithWork_polynomial a t)
  simpa only [prepareBasisEvaluationWithWork, prepareBasisEvaluationUsingSizesWithWork,
    Counted.bind_work, basisMemoryConstant, Nat.add_mul] using
    Nat.add_le_add hs (columnMemoryWithWork_polynomial (SeedSizes.prepareWithWork a t).value data hk)

/-- Coefficient for reading all basis bits at a selected edge. -/
def basisEvaluationConstant (a : ℕ) : ℕ := 60 * (a + 1) ^ 2 + tableScale a (basisReadConstant a)

theorem basisEvaluationWithWork_work_le (data : State (a * hOrder t)) (hk : data.size ≤ a * hOrder t)
    (e : Fin a × Ordinal t) :
    ((prepareBasisEvaluationWithWork data).value e).work ≤ basisEvaluationConstant a * (hOrder t) ^ 3 := by
  let h := hOrder t
  have hp : 0 < h := Nat.pow_pos (by decide)
  let sizes := (SeedSizes.prepareWithWork a t).value
  let j := sizes.joinEdgeWithWork e.1 e.2
  have hj : j.work ≤ (60 * (a + 1) ^ 2) * h ^ 3 := by
    rw [show j = joinMeasuredWithWork e.1 e.2 from sizes.joinEdgeWithWork_eq ..]
    exact raiseSeedWork hp (by decide : 2 ≤ 3)
      ((joinMeasuredWithWork_work_le e.1 e.2).trans
        ((Nat.mul_le_mul_left _ (seedSize_power_le hp (Nat.le_refl (a * h)) 2)).trans_eq (Nat.mul_assoc ..).symm))
  have he : (Counted.vectorOfFnWithWork (fun i => columnRead sizes data (columnMemoryWithWork sizes data).value i j.value)).work ≤
      tableScale a (basisReadConstant a) * h ^ 3 := by
    rw [columnMemoryWithWork_value]
    exact (Counted.vectorOfFnWithWork_work_le _ _ (fun i => columnRead_polynomial sizes data hk i j.value)).trans
      (tableScale_le hp hk (by decide : 2 ≤ 2) (Nat.le_refl (basisReadConstant a * h ^ 2)))
  exact (Nat.add_le_add hj he).trans_eq (Nat.add_mul ..).symm

private def actionEdgeWithWork (sizes : SeedSizes a t) (data : State (a * hOrder t)) (x : Ordinal t) (j : Fin data.size) :
    Counted (Fin (a * hOrder t)) := do
  let free ← (⟨data.free[j.val], 6 * (data.size + 1)⟩ : Counted (Fin (a * hOrder t)))
  let edge ← sizes.splitEdgeWithWork free
  let target ← ordinalMultiplyWithWork x edge.2
  sizes.joinEdgeWithWork edge.1 target

private theorem actionEdgeWithWork_value (sizes : SeedSizes a t) (data : State (a * hOrder t))
    (x : Ordinal t) (j : Fin data.size) :
    let edge := edgeOrdinals a t data.free[j.val]
    (actionEdgeWithWork sizes data x j).value = (edgeOrdinals a t).symm (edge.1, ordinalMultiply x edge.2) := by
  simp only [actionEdgeWithWork, Counted.bind_value, SeedSizes.splitEdgeWithWork_eq, SeedSizes.joinEdgeWithWork_eq,
    splitMeasuredWithWork_value, ordinalMultiplyWithWork_value,
    joinMeasuredWithWork_value, edgeOrdinals, Equiv.symm_symm]

private def actionEdgeConstant (a : ℕ) : ℕ := 6 * (a + 1) + (60 * (a + 1) ^ 2 + (6750 + 60 * (a + 1) ^ 2))

private theorem actionEdgeWithWork_polynomial (sizes : SeedSizes a t) (data : State (a * hOrder t))
    (hk : data.size ≤ a * hOrder t)
    (x : Ordinal t) (j : Fin data.size) :
    (actionEdgeWithWork sizes data x j).work ≤ actionEdgeConstant a * (hOrder t) ^ 3 := by
  let h := hOrder t
  have hp : 0 < h := Nat.pow_pos (by decide)
  have hPack : 60 * (a * h + 1) ^ 2 ≤ (60 * (a + 1) ^ 2) * h ^ 3 :=
    raiseSeedWork hp (by decide : 2 ≤ 3)
      ((Nat.mul_le_mul_left _ (seedSize_power_le hp (Nat.le_refl (a * h)) 2)).trans_eq (Nat.mul_assoc ..).symm)
  have hRead : 6 * (data.size + 1) ≤ (6 * (a + 1)) * h ^ 3 := calc
    _ ≤ 6 * ((a + 1) * h) := Nat.mul_le_mul_left _ (seedSize_succ_le hp hk)
    _ = (6 * (a + 1)) * h := (Nat.mul_assoc ..).symm
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.le_self_pow (by decide) _)
  simp only [actionEdgeWithWork, Counted.bind_work, SeedSizes.splitEdgeWithWork_eq, SeedSizes.joinEdgeWithWork_eq]
  exact (Nat.add_le_add hRead (Nat.add_le_add ((splitMeasuredWithWork_work_le _).trans hPack)
    (Nat.add_le_add ((ordinalMultiplyWithWork_work_le ..).trans (seedOperationWorkBound_polynomial t))
      ((joinMeasuredWithWork_work_le ..).trans hPack)))).trans_eq (by unfold actionEdgeConstant; ring)

private def actionTargetsWithWork (sizes : SeedSizes a t) (data : State (a * hOrder t)) (x : Ordinal t) :
    Counted (Vector (Fin (a * hOrder t)) data.size) :=
  Counted.vectorOfFnWithWork (actionEdgeWithWork sizes data x)

private def actionRead (sizes : SeedSizes a t) (data : State (a * hOrder t)) (memory : List (List Bit))
    (targets : Vector (Fin (a * hOrder t)) data.size) (i j : Fin data.size) : Counted Bit :=
  let bit := columnRead sizes data memory i targets[j.val]
  ⟨bit.value, bit.work + 6 * (data.size + 1)⟩

private def actionTableRow (sizes : SeedSizes a t) (data : State (a * hOrder t)) (memory : List (List Bit))
    (x : Ordinal t) :
    Counted (Vector (Word data.size) data.size) := do
  let targets ← actionTargetsWithWork sizes data x
  Counted.vectorOfFnWithWork fun i => Counted.vectorOfFnWithWork (actionRead sizes data memory targets i)

private theorem actionTableRow_value (sizes : SeedSizes a t) (data : State (a * hOrder t)) (x : Ordinal t) :
    (actionTableRow sizes data (columnMemory data) x).value = Vector.ofFn (shiftRow data x) := by
  simp only [actionTableRow, actionTargetsWithWork, Counted.bind_value, Counted.vectorOfFnWithWork_value]
  apply Vector.ext
  intro i hi
  simp only [Vector.getElem_ofFn]
  apply Vector.ext
  intro j hj
  simp only [Vector.getElem_ofFn, actionRead, actionEdgeWithWork_value, columnRead_value, shiftRow, word,
    Vector.getElem_map]
  rfl

private def actionCellConstant (a : ℕ) : ℕ := basisReadConstant a + 6 * (a + 1)

private def actionRowConstant (a : ℕ) : ℕ :=
  tableScale a (actionEdgeConstant a) + tableScale a (tableScale a (actionCellConstant a))

private theorem actionTableRow_polynomial (sizes : SeedSizes a t) (data : State (a * hOrder t))
    (hk : data.size ≤ a * hOrder t) (x : Ordinal t) :
    (actionTableRow sizes data (columnMemory data) x).work ≤ actionRowConstant a * (hOrder t) ^ 4 := by
  let h := hOrder t
  let targets := actionTargetsWithWork sizes data x
  let read := actionRead sizes data (columnMemory data) targets.value
  have hp : 0 < h := Nat.pow_pos (by decide)
  have hTargets : targets.work ≤ tableScale a (actionEdgeConstant a) * h ^ 4 := by
    unfold targets actionTargetsWithWork
    exact (Counted.vectorOfFnWithWork_work_le _ _ (actionEdgeWithWork_polynomial sizes data hk x)).trans
      (tableScale_le hp hk (by decide : 2 ≤ 3) (Nat.le_refl (actionEdgeConstant a * h ^ 3)))
  have hAddr : 6 * (data.size + 1) ≤ (6 * (a + 1)) * h ^ 2 := calc
    _ ≤ 6 * ((a + 1) * h) := Nat.mul_le_mul_left _ (seedSize_succ_le hp hk)
    _ = (6 * (a + 1)) * h := (Nat.mul_assoc ..).symm
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.le_self_pow (by decide) _)
  have hRead (i j : Fin data.size) : (read i j).work ≤ actionCellConstant a * h ^ 2 :=
    (Nat.add_le_add (columnRead_polynomial sizes data hk i targets.value[j.val]) hAddr).trans_eq (Nat.add_mul ..).symm
  have hRow (i : Fin data.size) :
      (Counted.vectorOfFnWithWork (read i)).work ≤ tableScale a (actionCellConstant a) * h ^ 3 :=
    (Counted.vectorOfFnWithWork_work_le _ _ (hRead i)).trans
      (tableScale_le hp hk (by decide : 2 ≤ 2) (Nat.le_refl (actionCellConstant a * h ^ 2)))
  have hTables : (Counted.vectorOfFnWithWork (fun i => Counted.vectorOfFnWithWork (read i))).work ≤
      tableScale a (tableScale a (actionCellConstant a)) * h ^ 4 :=
    (Counted.vectorOfFnWithWork_work_le _ _ hRow).trans
      (tableScale_le hp hk (by decide : 2 ≤ 3) (Nat.le_refl (tableScale a (actionCellConstant a) * h ^ 3)))
  exact (Nat.add_le_add hTargets hTables).trans_eq (Nat.add_mul ..).symm

/-- Compute all four bit tables using the stored seed and edge cardinalities. -/
def buildTablesUsingSizesWithWork (sizes : SeedSizes a t) (data : State (a * hOrder t)) :
    Counted (Tables data.size t) :=
  let memory := columnMemoryWithWork sizes data
  let products := Counted.vectorOfFnUsingSizeWithWork sizes.order sizes.order_eq fun x =>
    Counted.vectorOfFnUsingSizeWithWork sizes.order sizes.order_eq fun y => ordinalMultiplyWithWork x y >>= writeOrdinal
  let inverses := Counted.vectorOfFnUsingSizeWithWork sizes.order sizes.order_eq fun x =>
    ordinalInvertWithWork x >>= writeOrdinal
  let actions := Counted.vectorOfFnUsingSizeWithWork sizes.order sizes.order_eq (actionTableRow sizes data memory.value)
  let inverseActions := Counted.vectorOfFnUsingSizeWithWork sizes.order sizes.order_eq fun x =>
    ordinalInvertWithWork x >>= actionTableRow sizes data memory.value
  ⟨⟨products.value, inverses.value, actions.value, inverseActions.value⟩,
    memory.work + products.work + inverses.work + actions.work + inverseActions.work⟩

theorem buildTablesUsingSizesWithWork_value (sizes : SeedSizes a t) (data : State (a * hOrder t)) :
    (buildTablesUsingSizesWithWork sizes data).value = buildTables data := by
  simp only [buildTablesUsingSizesWithWork, buildTables, columnMemoryWithWork_value,
    Counted.vectorOfFnUsingSizeWithWork_eq, Counted.vectorOfFnWithWork_value,
    Counted.bind_value, ordinalMultiplyWithWork_value, ordinalInvertWithWork_value, writeOrdinal_value,
    actionTableRow_value]

private def seedTableWordConstant : ℕ := 6750 + tableScale 1 8

def tableWorkConstant (a : ℕ) : ℕ :=
  columnMemoryConstant a + tableScale 1 (tableScale 1 seedTableWordConstant) + tableScale 1 seedTableWordConstant +
    tableScale 1 (actionRowConstant a) + tableScale 1 (6750 + actionRowConstant a)

/-- Bound construction of the four tables, including addressing and packed reads. -/
theorem buildTablesUsingSizesWithWork_polynomial (sizes : SeedSizes a t) (data : State (a * hOrder t))
    (hk : data.size ≤ a * hOrder t) :
    (buildTablesUsingSizesWithWork sizes data).work ≤ tableWorkConstant a * (hOrder t) ^ 5 := by
  let h := hOrder t
  let C := seedTableWordConstant
  let D := actionRowConstant a
  let memory := columnMemory data
  have hp : 0 < h := Nat.pow_pos (by decide)
  have hg : h ≤ 1 * h := by rw [Nat.one_mul]
  have hMul (x y : Ordinal t) : (ordinalMultiplyWithWork x y >>= writeOrdinal).work ≤ C * h ^ 3 :=
    (Nat.add_le_add ((ordinalMultiplyWithWork_work_le x y).trans (seedOperationWorkBound_polynomial t))
      (writeOrdinal_polynomial (ordinalMultiplyWithWork x y).value)).trans_eq (Nat.add_mul ..).symm
  have hInv (x : Ordinal t) : (ordinalInvertWithWork x >>= writeOrdinal).work ≤ C * h ^ 3 :=
    (Nat.add_le_add ((ordinalInvertWithWork_work_le x).trans (seedOperationWorkBound_polynomial t))
      (writeOrdinal_polynomial (ordinalInvertWithWork x).value)).trans_eq (Nat.add_mul ..).symm
  have hProductRow (x : Ordinal t) :
      (Counted.vectorOfFnWithWork (fun y => ordinalMultiplyWithWork x y >>= writeOrdinal)).work ≤ tableScale 1 C * h ^ 4 :=
    (Counted.vectorOfFnWithWork_work_le _ _ (hMul x)).trans
      (tableScale_le hp hg (by decide : 2 ≤ 3) (Nat.le_refl (C * h ^ 3)))
  have hProducts : (Counted.vectorOfFnWithWork (fun x =>
      Counted.vectorOfFnWithWork (fun y => ordinalMultiplyWithWork x y >>= writeOrdinal))).work ≤
      tableScale 1 (tableScale 1 C) * h ^ 5 :=
    (Counted.vectorOfFnWithWork_work_le _ _ hProductRow).trans
      (tableScale_le hp hg (by decide : 2 ≤ 4) (Nat.le_refl (tableScale 1 C * h ^ 4)))
  have hInverses : (Counted.vectorOfFnWithWork (fun x => ordinalInvertWithWork x >>= writeOrdinal)).work ≤
      tableScale 1 C * h ^ 5 :=
    raiseSeedWork hp (by decide : 4 ≤ 5) ((Counted.vectorOfFnWithWork_work_le _ _ hInv).trans
      (tableScale_le hp hg (by decide : 2 ≤ 3) (Nat.le_refl (C * h ^ 3))))
  have hActions : (Counted.vectorOfFnWithWork (actionTableRow sizes data memory)).work ≤ tableScale 1 D * h ^ 5 :=
    (Counted.vectorOfFnWithWork_work_le _ _ (actionTableRow_polynomial sizes data hk)).trans
      (tableScale_le hp hg (by decide : 2 ≤ 4) (Nat.le_refl (D * h ^ 4)))
  have hInverseRow (x : Ordinal t) :
      (ordinalInvertWithWork x >>= actionTableRow sizes data memory).work ≤ (6750 + D) * h ^ 4 :=
    (Nat.add_le_add (raiseSeedWork hp (by decide : 3 ≤ 4)
      ((ordinalInvertWithWork_work_le x).trans (seedOperationWorkBound_polynomial t)))
      (actionTableRow_polynomial sizes data hk (ordinalInvertWithWork x).value)).trans_eq (Nat.add_mul ..).symm
  have hInverseActions :
      (Counted.vectorOfFnWithWork (fun x => ordinalInvertWithWork x >>= actionTableRow sizes data memory)).work ≤
      tableScale 1 (6750 + D) * h ^ 5 :=
    (Counted.vectorOfFnWithWork_work_le _ _ hInverseRow).trans
      (tableScale_le hp hg (by decide : 2 ≤ 4) (Nat.le_refl ((6750 + D) * h ^ 4)))
  have hMemory := raiseSeedWork hp (by decide : 4 ≤ 5) (columnMemoryWithWork_polynomial sizes data hk)
  simp only [buildTablesUsingSizesWithWork, columnMemoryWithWork_value, Counted.vectorOfFnUsingSizeWithWork_eq]
  calc
    _ ≤ columnMemoryConstant a * h ^ 5 + tableScale 1 (tableScale 1 C) * h ^ 5 + tableScale 1 C * h ^ 5 +
        tableScale 1 D * h ^ 5 + tableScale 1 (6750 + D) * h ^ 5 :=
      Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add hMemory hProducts) hInverses) hActions)
        hInverseActions
    _ = _ := by dsimp only [tableWorkConstant, C, D]; ring

/-- Compute all four bit tables from an ordered seed basis, including cardinality setup. -/
def buildTablesWithWork (data : State (a * hOrder t)) : Counted (Tables data.size t) := do
  let sizes ← SeedSizes.prepareWithWork a t
  buildTablesUsingSizesWithWork sizes data

theorem buildTablesWithWork_value (data : State (a * hOrder t)) :
    (buildTablesWithWork data).value = buildTables data :=
  buildTablesUsingSizesWithWork_value (SeedSizes.prepareWithWork a t).value data

theorem buildTablesWithWork_polynomial (data : State (a * hOrder t)) (hk : data.size ≤ a * hOrder t) :
    (buildTablesWithWork data).work ≤ (SeedSizes.workConstant a + tableWorkConstant a) * (hOrder t) ^ 5 := by
  have hs := raiseSeedWork (Nat.pow_pos (by decide : 0 < 2)) (by decide : 3 ≤ 5)
    (SeedSizes.prepareWithWork_polynomial a t)
  simpa only [buildTablesWithWork, Counted.bind_work, Nat.add_mul] using
    Nat.add_le_add hs (buildTablesUsingSizesWithWork_polynomial (SeedSizes.prepareWithWork a t).value data hk)

end QLDPCEncoding.CongruenceSeed.SLThreeAddress.PackedArithmetic
