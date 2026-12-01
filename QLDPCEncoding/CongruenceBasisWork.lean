import QLDPCEncoding.BinaryIndexedElimination
import QLDPCEncoding.CongruenceEdgeAddresses
import QLDPCEncoding.CongruenceSeedBitWork
import QLDPCEncoding.CongruenceSeedSizes

/-!
# Building and eliminating the seed check rows

Expand the literal rows in the seed edge order with binary cursors. The
row and edge indices split by binary division, and compared addresses
use copied binary words. The shifted corner uses counted seed arithmetic.
Ordered elimination acts on those rows and retains the same free edges
as the reference construction.
-/

namespace QLDPCEncoding.CongruenceSeed.SLThreeAddress

open BinaryKernelElimination BinaryWordWork

variable {a c t : ℕ}

private def ordinalEquality (x y : Ordinal t) : Counted Bool :=
  let width := 8 * t
  let lhs := copyWordWithWork width x.val
  let rhs := copyWordWithWork width y.val
  let forward := lessWithWork lhs.value rhs.value
  let backward := lessWithWork rhs.value lhs.value
  ⟨!(forward.value || backward.value), lhs.work + rhs.work + forward.work + backward.work + 4 * (width + 1) + 3⟩

private theorem ordinalEquality_value (x y : Ordinal t) : (ordinalEquality x y).value = decide (x = y) := by
  simp only [ordinalEquality, lessWithWork_value_toNat, copyWordWithWork_value, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt x.isLt, Nat.mod_eq_of_lt y.isLt]
  by_cases hxy : x.val < y.val
  · have hn : x ≠ y := fun he => Nat.ne_of_lt hxy (congrArg Fin.val he)
    simp [hxy, hn]
  · by_cases hyx : y.val < x.val
    · have hn : x ≠ y := fun he => Nat.ne_of_lt hyx (congrArg Fin.val he.symm)
      simp [hxy, hyx, hn]
    · have he : x = y := Fin.ext (by omega)
      simp [he]

private theorem ordinalEquality_work (x y : Ordinal t) :
    (ordinalEquality x y).work = 32 * (8 * t) + 9 := by
  simp only [ordinalEquality, copyWordWithWork_work, lessWithWork_work]
  omega

private def cornerAddress (s : Fin a → Ordinal t) (side : Bool) (g : Ordinal t) (j : Fin a) :
    Counted (Ordinal t) :=
  if side then do
    let shift ← ordinalInvertWithWork (s j)
    ordinalMultiplyWithWork g shift
  else pure g

private theorem cornerAddress_value (s : Fin a → Ordinal t) (side : Bool) (g : Ordinal t) (j : Fin a) :
    (cornerAddress s side g j).value = if side then ordinalMultiply g (ordinalInvert (s j)) else g := by
  cases side <;> simp [cornerAddress, ordinalMultiplyWithWork_value, ordinalInvertWithWork_value]

private theorem cornerAddress_work_le (s : Fin a → Ordinal t) (side : Bool) (g : Ordinal t) (j : Fin a) :
    (cornerAddress s side g j).work ≤ 2 * seedOperationWorkBound t := by
  cases side with
  | false => exact Nat.zero_le _
  | true =>
    simpa only [cornerAddress, if_true, Counted.bind_work, two_mul] using
      Nat.add_le_add (ordinalInvertWithWork_work_le (s j))
        (ordinalMultiplyWithWork_work_le g (ordinalInvertWithWork (s j)).value)

private theorem checkStride_eq {order : ℕ} (counts : CheckRowSizes c 1 order) : counts.row = c * order := by
  rw [counts.row_eq, counts.column_eq, Nat.one_mul]

private def seedCheckOrdinalWithWork (order stride : ℕ) (ho : order = 2 ^ (8 * t)) (hs : stride = c * order)
    (i : Fin (2 * (c * 2 ^ (8 * t)))) : Counted (Bool × Fin c × Ordinal t) :=
  let side := splitMeasuredWithWork (m := 2) (n := stride)
    (i.cast (congrArg (2 * ·) (hs.trans (congrArg (c * ·) ho)).symm))
  let row := splitMeasuredWithWork (m := c) (n := order) (side.value.2.cast hs)
  ⟨(finTwoEquiv side.value.1, row.value.1, row.value.2.cast ho), side.work + row.work + 2⟩

private theorem seedCheckOrdinalWithWork_value (order stride : ℕ) (ho : order = 2 ^ (8 * t)) (hs : stride = c * order)
    (i : Fin (2 * (c * 2 ^ (8 * t)))) :
    (seedCheckOrdinalWithWork order stride ho hs i).value = checkOrdinals c t i := by
  subst order
  subst stride
  simp only [seedCheckOrdinalWithWork, splitMeasuredWithWork_value]
  rfl

private theorem seedCheckOrdinalWithWork_work_le (order stride : ℕ) (ho : order = 2 ^ (8 * t))
    (hs : stride = c * order) (i : Fin (2 * (c * 2 ^ (8 * t)))) :
    (seedCheckOrdinalWithWork order stride ho hs i).work ≤
      60 * (2 * (c * 2 ^ (8 * t)) + 1) ^ 2 + 60 * (c * 2 ^ (8 * t) + 1) ^ 2 + 2 := by
  subst order
  subst stride
  exact Nat.add_le_add_right (Nat.add_le_add (splitMeasuredWithWork_work_le i) (splitMeasuredWithWork_work_le _)) 2

private def checkCell (sizes : SeedSizes a t) (s : Fin a → Ordinal t) (P : Matrix (Fin c) (Fin a) Bit)
    (row : Bool × Fin c × Ordinal t) (j : Fin (a * 2 ^ (8 * t))) : Counted Bit := do
  let edge ← sizes.splitEdgeWithWork j
  let target ← cornerAddress s row.1 row.2.2 edge.1
  let same ← ordinalEquality edge.2 target
  ⟨if same then P row.2.1 edge.1 else 0, 3⟩

private theorem checkCell_value (sizes : SeedSizes a t) (s : Fin a → Ordinal t) (P : Matrix (Fin c) (Fin a) Bit)
    (i : Fin (2 * (c * 2 ^ (8 * t)))) (j : Fin (a * 2 ^ (8 * t))) :
    (checkCell sizes s P (checkOrdinals c t i) j).value = word (rowBits s P i) j := by
  simp only [checkCell, Counted.bind_value, SeedSizes.splitEdgeWithWork_eq, splitMeasuredWithWork_value, cornerAddress_value,
    ordinalEquality_value, decide_eq_true_eq, word, rowBits, Vector.getElem_ofFn]
  rfl

private def checkedRowWithWork (sizes : SeedSizes a t) (counts : CheckRowSizes c 1 sizes.order)
    (s : Fin a → Ordinal t) (P : Matrix (Fin c) (Fin a) Bit)
    (i : Fin (2 * (c * 2 ^ (8 * t)))) : Counted (Word (a * 2 ^ (8 * t))) := do
  let row ← seedCheckOrdinalWithWork sizes.order counts.row sizes.order_eq (checkStride_eq counts) i
  Counted.vectorOfFnUsingSizeWithWork sizes.edges sizes.edges_reference (checkCell sizes s P row)

private theorem checkedRowWithWork_value (sizes : SeedSizes a t) (counts : CheckRowSizes c 1 sizes.order)
    (s : Fin a → Ordinal t) (P : Matrix (Fin c) (Fin a) Bit) (i : Fin (2 * (c * 2 ^ (8 * t)))) :
    (checkedRowWithWork sizes counts s P i).value = rowBits s P i := by
  simp only [checkedRowWithWork, Counted.bind_value, seedCheckOrdinalWithWork_value,
    Counted.vectorOfFnUsingSizeWithWork_eq, Counted.vectorOfFnWithWork_value]
  apply Vector.ext
  intro j hj
  simpa only [Vector.getElem_ofFn, word] using checkCell_value sizes s P i ⟨j, hj⟩

private def checkRowsUsingSizesWithWork (sizes : SeedSizes a t) (counts : CheckRowSizes c 1 sizes.order)
    (s : Fin a → Ordinal t) (P : Matrix (Fin c) (Fin a) Bit) : Counted (List (Word (a * 2 ^ (8 * t)))) :=
  Counted.listOfFnUsingSizeWithWork counts.total
    (counts.total_eq.trans (congrArg (2 * ·) ((checkStride_eq counts).trans (congrArg (c * ·) sizes.order_eq))))
    (checkedRowWithWork sizes counts s P)

private theorem checkRowsUsingSizesWithWork_value (sizes : SeedSizes a t) (counts : CheckRowSizes c 1 sizes.order)
    (s : Fin a → Ordinal t) (P : Matrix (Fin c) (Fin a) Bit) :
    (checkRowsUsingSizesWithWork sizes counts s P).value = checkRows s P := by
  simp only [checkRowsUsingSizesWithWork, Counted.listOfFnUsingSizeWithWork_eq, Counted.listOfFnWithWork_value,
    checkedRowWithWork_value, checkRows, List.finRange, List.map_ofFn, Function.comp_def]

def checkRowsWithWork (s : Fin a → Ordinal t) (P : Matrix (Fin c) (Fin a) Bit) :
    Counted (List (Word (a * 2 ^ (8 * t)))) := do
  let sizes ← SeedSizes.prepareWithWork a t
  let counts ← CheckRowSizes.prepareWithWork c 1 sizes.order
  checkRowsUsingSizesWithWork sizes counts s P

theorem checkRowsWithWork_value (s : Fin a → Ordinal t) (P : Matrix (Fin c) (Fin a) Bit) :
    (checkRowsWithWork s P).value = checkRows s P := by
  simp only [checkRowsWithWork, Counted.bind_value, checkRowsUsingSizesWithWork_value]

private theorem seedSize_succ_le (d : ℕ) {h : ℕ} (hp : 0 < h) : d * h + 1 ≤ (d + 1) * h := by
  rw [Nat.add_mul, Nat.one_mul]
  exact Nat.add_le_add_left hp _

private theorem seedSize_square_le (d : ℕ) {h : ℕ} (hp : 0 < h) :
    (d * h + 1) ^ 2 ≤ (d + 1) ^ 2 * h ^ 2 := by
  rw [← Nat.mul_pow]
  exact Nat.pow_le_pow_left (seedSize_succ_le d hp) 2

private theorem seedTable_control_le (d : ℕ) {h : ℕ} (hp : 0 < h) :
    Counted.tableControlWork (d * h) ≤ (2000 * (d + 1) ^ 2) * h ^ 2 := by
  rw [Nat.mul_assoc]
  exact Nat.mul_le_mul_left _ (seedSize_square_le d hp)

private def checkCellConstant (a : ℕ) : ℕ := 60 * (a + 1) ^ 2 + 13544

private theorem checkCell_polynomial (sizes : SeedSizes a t) (s : Fin a → Ordinal t) (P : Matrix (Fin c) (Fin a) Bit)
    (row : Bool × Fin c × Ordinal t) (j : Fin (a * 2 ^ (8 * t))) :
    (checkCell sizes s P row j).work ≤ checkCellConstant a * (2 ^ (8 * t)) ^ 3 := by
  let h := 2 ^ (8 * t)
  have hp : 0 < h := Nat.pow_pos (by decide)
  have hhi : h ≤ h ^ 3 := by
    simpa only [pow_one] using Nat.pow_le_pow_right hp (by decide : 1 ≤ 3)
  have hi : 60 * (a * h + 1) ^ 2 ≤ (60 * (a + 1) ^ 2) * h ^ 3 := calc
    _ ≤ 60 * ((a + 1) ^ 2 * h ^ 2) := Nat.mul_le_mul_left _ (seedSize_square_le a hp)
    _ = (60 * (a + 1) ^ 2) * h ^ 2 := (Nat.mul_assoc ..).symm
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hp (by decide))
  simp only [checkCell, Counted.bind_work, SeedSizes.splitEdgeWithWork_eq, ordinalEquality_work]
  calc
    _ ≤ (60 * (a + 1) ^ 2) * h ^ 3 + (2 * (6750 * h ^ 3) + (32 * h ^ 3 + 9 * h ^ 3 + 3 * h ^ 3)) := by
      apply Nat.add_le_add ((splitMeasuredWithWork_work_le j).trans hi)
      apply Nat.add_le_add ((cornerAddress_work_le ..).trans
        (Nat.mul_le_mul_left _ (seedOperationWorkBound_polynomial t)))
      exact Nat.add_le_add (Nat.add_le_add
        (Nat.mul_le_mul_left _ (Nat.lt_two_pow_self.le.trans hhi))
        (Nat.le_mul_of_pos_right _ (Nat.pow_pos hp))) (Nat.le_mul_of_pos_right _ (Nat.pow_pos hp))
    _ = _ := by unfold checkCellConstant; ring

private def checkRowConstant (a c : ℕ) : ℕ :=
  60 * (2 * c + 1) ^ 2 + 60 * (c + 1) ^ 2 + 2 + (a + 1) * (checkCellConstant a + 2000 * (a + 1) ^ 2)

private theorem checkedRowWithWork_polynomial (sizes : SeedSizes a t) (counts : CheckRowSizes c 1 sizes.order)
    (s : Fin a → Ordinal t) (P : Matrix (Fin c) (Fin a) Bit) (i : Fin (2 * (c * 2 ^ (8 * t)))) :
    (checkedRowWithWork sizes counts s P i).work ≤ checkRowConstant a c * (2 ^ (8 * t)) ^ 4 := by
  let h := 2 ^ (8 * t)
  have hp : 0 < h := Nat.pow_pos (by decide)
  have hPower : h ^ 2 ≤ h ^ 4 := Nat.pow_le_pow_right hp (by decide)
  have hSquare (d : ℕ) : 60 * (d * h + 1) ^ 2 ≤ (60 * (d + 1) ^ 2) * h ^ 4 := calc
    _ ≤ 60 * ((d + 1) ^ 2 * h ^ 2) := Nat.mul_le_mul_left _ (seedSize_square_le d hp)
    _ = (60 * (d + 1) ^ 2) * h ^ 2 := (Nat.mul_assoc ..).symm
    _ ≤ _ := Nat.mul_le_mul_left _ hPower
  let ordinal := seedCheckOrdinalWithWork sizes.order counts.row sizes.order_eq (checkStride_eq counts) i
  have hs : ordinal.work ≤ (60 * (2 * c + 1) ^ 2 + 60 * (c + 1) ^ 2 + 2) * h ^ 4 := calc
    _ ≤ 60 * (2 * (c * h) + 1) ^ 2 + 60 * (c * h + 1) ^ 2 + 2 := seedCheckOrdinalWithWork_work_le ..
    _ ≤ (60 * (2 * c + 1) ^ 2) * h ^ 4 + (60 * (c + 1) ^ 2) * h ^ 4 + 2 * h ^ 4 :=
      Nat.add_le_add (Nat.add_le_add (by simpa only [Nat.mul_assoc] using hSquare (2 * c)) (hSquare c))
        (Nat.le_mul_of_pos_right _ (Nat.pow_pos hp))
    _ = _ := by ring
  have he : (Counted.vectorOfFnWithWork (checkCell sizes s P ordinal.value)).work ≤
      ((a + 1) * (checkCellConstant a + 2000 * (a + 1) ^ 2)) * h ^ 4 := calc
    _ ≤ (a * h + 1) * (checkCellConstant a * h ^ 3 + Counted.tableControlWork (a * h)) :=
      Counted.vectorOfFnWithWork_work_le _ _ (checkCell_polynomial sizes s P ordinal.value)
    _ ≤ ((a + 1) * h) * (checkCellConstant a * h ^ 3 + (2000 * (a + 1) ^ 2) * h ^ 3) :=
      Nat.mul_le_mul (seedSize_succ_le a hp) (Nat.add_le_add_left
        ((seedTable_control_le a hp).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hp (by decide)))) _)
    _ = _ := by ring
  simp only [checkedRowWithWork, Counted.bind_work, Counted.vectorOfFnUsingSizeWithWork_eq]
  exact (Nat.add_le_add hs he).trans_eq (by unfold checkRowConstant; ring)

private def rowsUsingSizesConstant (a c : ℕ) : ℕ :=
  (2 * c + 1) * (checkRowConstant a c + 2000 * (2 * c + 1) ^ 2)

private theorem checkRowsUsingSizesWithWork_polynomial (sizes : SeedSizes a t) (counts : CheckRowSizes c 1 sizes.order)
    (s : Fin a → Ordinal t) (P : Matrix (Fin c) (Fin a) Bit) :
    (checkRowsUsingSizesWithWork sizes counts s P).work ≤ rowsUsingSizesConstant a c * (2 ^ (8 * t)) ^ 5 := by
  let h := 2 ^ (8 * t)
  have hp : 0 < h := Nat.pow_pos (by decide)
  have hc : Counted.tableControlWork (2 * (c * h)) ≤ (2000 * (2 * c + 1) ^ 2) * h ^ 4 := by
    rw [← Nat.mul_assoc]
    exact (seedTable_control_le (2 * c) hp).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hp (by decide)))
  simp only [checkRowsUsingSizesWithWork, Counted.listOfFnUsingSizeWithWork_eq]
  calc
    _ ≤ (2 * (c * h) + 1) * (checkRowConstant a c * h ^ 4 + Counted.tableControlWork (2 * (c * h))) :=
      Counted.listOfFnWithWork_work_le _ _ (checkedRowWithWork_polynomial sizes counts s P)
    _ ≤ ((2 * c + 1) * h) * (checkRowConstant a c * h ^ 4 + (2000 * (2 * c + 1) ^ 2) * h ^ 4) :=
      Nat.mul_le_mul (by simpa only [Nat.mul_assoc] using seedSize_succ_le (2 * c) hp) (Nat.add_le_add_left hc _)
    _ = _ := by unfold rowsUsingSizesConstant; ring

def checkRowsWorkConstant (a c : ℕ) : ℕ :=
  SeedSizes.workConstant a + (SeedSizes.checkWorkConstant c + rowsUsingSizesConstant a c)

private theorem countsWork_le (sizes : SeedSizes a t) (c : ℕ) :
    (CheckRowSizes.prepareWithWork c 1 sizes.order).work ≤ SeedSizes.checkWorkConstant c * (2 ^ (8 * t)) ^ 5 :=
  (sizes.prepareChecksWithWork_polynomial c).trans
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (Nat.pow_pos (by decide)) (by decide)))

theorem checkRowsWithWork_polynomial (s : Fin a → Ordinal t) (P : Matrix (Fin c) (Fin a) Bit) :
    (checkRowsWithWork s P).work ≤ checkRowsWorkConstant a c * (2 ^ (8 * t)) ^ 5 := by
  let sizes := SeedSizes.prepareWithWork a t
  let counts := CheckRowSizes.prepareWithWork c 1 sizes.value.order
  have hs := (SeedSizes.prepareWithWork_polynomial a t).trans
    (Nat.mul_le_mul_left (SeedSizes.workConstant a) (Nat.pow_le_pow_right (Nat.pow_pos (by decide : 0 < 2))
      (by decide : 3 ≤ 5)))
  simpa only [checkRowsWithWork, Counted.bind_work, checkRowsWorkConstant, Nat.add_mul] using
    Nat.add_le_add hs (Nat.add_le_add (countsWork_le sizes.value c)
      (checkRowsUsingSizesWithWork_polynomial sizes.value counts.value s P))

/-- Compute the seed basis using the same stored dimensions for the rows and elimination. -/
def basisUsingSizesWithWork (sizes : SeedSizes a t) (s : Fin a → Ordinal t) (P : Matrix (Fin c) (Fin a) Bit) :
    Counted (State (a * 2 ^ (8 * t))) :=
  let counts := CheckRowSizes.prepareWithWork c 1 sizes.order
  let rows := checkRowsUsingSizesWithWork sizes counts.value s P
  let state := initialWithIndexWork sizes.edges
  let input : List (Word sizes.edges) := cast (congrArg (fun n => List (Word n)) sizes.edges_reference.symm) rows.value
  let out := reduceWithIndexWork input state.value
  ⟨cast (congrArg State sizes.edges_reference) out.value, counts.work + (rows.work + (state.work + out.work))⟩

theorem basisUsingSizesWithWork_value (sizes : SeedSizes a t) (s : Fin a → Ordinal t) (P : Matrix (Fin c) (Fin a) Bit) :
    (basisUsingSizesWithWork sizes s P).value = basisTable s P := by
  rw [sizes.eq_reference]
  let sizes := SeedSizes.reference a t
  let counts := CheckRowSizes.prepareWithWork c 1 sizes.order
  change (reduceWithIndexWork (checkRowsUsingSizesWithWork sizes counts.value s P).value
    (initialWithIndexWork (a * 2 ^ (8 * t))).value).value = _
  simp only [initialWithIndexWork_value, reduceWithIndexWork_value, checkRowsUsingSizesWithWork_value,
    basisTable, kernelColumns]

def basisUsingSizesConstant (a c : ℕ) : ℕ :=
  SeedSizes.checkWorkConstant c + (rowsUsingSizesConstant a c + (7000 * (a + 1) ^ 4 + 2 * c * (20000 * (a + 1) ^ 4)))

theorem basisUsingSizesWithWork_polynomial (sizes : SeedSizes a t) (s : Fin a → Ordinal t)
    (P : Matrix (Fin c) (Fin a) Bit) :
    (basisUsingSizesWithWork sizes s P).work ≤ basisUsingSizesConstant a c * (2 ^ (8 * t)) ^ 5 := by
  rw [sizes.eq_reference]
  let h := 2 ^ (8 * t)
  let n := a * h
  let sizes := SeedSizes.reference a t
  let counts := CheckRowSizes.prepareWithWork c 1 sizes.order
  let rows := checkRowsUsingSizesWithWork sizes counts.value s P
  have hlen : rows.value.length = 2 * (c * h) := by
    rw [show rows.value = checkRows s P from checkRowsUsingSizesWithWork_value ..]
    simp only [checkRows, List.length_map, List.length_finRange, h]
  have hp : 0 < h := Nat.pow_pos (by decide)
  have hs : (n + 1) ^ 4 ≤ (a + 1) ^ 4 * h ^ 4 := by
    rw [← Nat.mul_pow]
    exact Nat.pow_le_pow_left (seedSize_succ_le a hp) 4
  have hInit : (initialWithIndexWork n).work ≤ (7000 * (a + 1) ^ 4) * h ^ 5 := calc
    _ ≤ 7000 * ((a + 1) ^ 4 * h ^ 4) :=
      (initialWithIndexWork_work_le n).trans (Nat.mul_le_mul_left _ hs)
    _ = (7000 * (a + 1) ^ 4) * h ^ 4 := (Nat.mul_assoc ..).symm
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hp (by decide))
  have hElim : (reduceWithIndexWork rows.value (initialWithIndexWork n).value).work ≤
      2 * c * (20000 * (a + 1) ^ 4) * h ^ 5 := by
    rw [initialWithIndexWork_value]
    calc
      _ ≤ rows.value.length * indexedRowWork n := reduceWithIndexWork_work_le _ _ le_rfl
      _ ≤ (2 * (c * h)) * (20000 * ((a + 1) ^ 4 * h ^ 4)) :=
        Nat.mul_le_mul hlen.le (Nat.mul_le_mul_left _ hs)
      _ = _ := by ring
  have hRows := checkRowsUsingSizesWithWork_polynomial sizes counts.value s P
  change counts.work + (rows.work + ((initialWithIndexWork n).work +
    (reduceWithIndexWork rows.value (initialWithIndexWork n).value).work)) ≤ _
  simpa only [basisUsingSizesConstant, Nat.add_mul] using
    Nat.add_le_add (countsWork_le sizes c) (Nat.add_le_add hRows (Nat.add_le_add hInit hElim))

def basisWithWork (s : Fin a → Ordinal t) (P : Matrix (Fin c) (Fin a) Bit) :
    Counted (State (a * 2 ^ (8 * t))) := do
  let sizes ← SeedSizes.prepareWithWork a t
  basisUsingSizesWithWork sizes s P

theorem basisWithWork_value (s : Fin a → Ordinal t) (P : Matrix (Fin c) (Fin a) Bit) :
    (basisWithWork s P).value = basisTable s P :=
  basisUsingSizesWithWork_value (SeedSizes.prepareWithWork a t).value s P

def basisWorkConstant (a c : ℕ) : ℕ := SeedSizes.workConstant a + basisUsingSizesConstant a c

/-- Count seed dimensions, row construction, and elimination. -/
theorem basisWithWork_polynomial (s : Fin a → Ordinal t) (P : Matrix (Fin c) (Fin a) Bit) :
    (basisWithWork s P).work ≤ basisWorkConstant a c * (2 ^ (8 * t)) ^ 5 := by
  have hs := (SeedSizes.prepareWithWork_polynomial a t).trans
    (Nat.mul_le_mul_left (SeedSizes.workConstant a) (Nat.pow_le_pow_right (Nat.pow_pos (by decide : 0 < 2))
      (by decide : 3 ≤ 5)))
  simpa only [basisWithWork, Counted.bind_work, basisWorkConstant, Nat.add_mul] using
    Nat.add_le_add hs (basisUsingSizesWithWork_polynomial (SeedSizes.prepareWithWork a t).value s P)

end QLDPCEncoding.CongruenceSeed.SLThreeAddress
