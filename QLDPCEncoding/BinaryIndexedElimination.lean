import QLDPCEncoding.BinaryKernelElimination
import QLDPCEncoding.OrdinalTableWork

/-!
# Ordered elimination with measured index operations

Binary cursors enumerate the pairings, pivot candidates, and column
updates. A binary comparison skips the deleted position, and the
surviving free coordinates are copied as packed words.
-/

namespace QLDPCEncoding.BinaryKernelElimination

open BinaryWordWork

variable {n k : ℕ}

private theorem tableWork_power_le {m n K C j : ℕ} (hm : m ≤ n) (hj : 2 ≤ j)
    (h : K ≤ C * (n + 1) ^ j) :
    (m + 1) * (K + Counted.tableControlWork m) ≤ (C + 2000) * (n + 1) ^ (j + 1) := by
  have hs := Nat.add_le_add_right hm 1
  have hc : Counted.tableControlWork m ≤ 2000 * (n + 1) ^ j :=
    Nat.mul_le_mul_left _ ((Nat.pow_le_pow_left hs 2).trans (Nat.pow_le_pow_right (Nat.succ_pos n) hj))
  calc
    _ ≤ (n + 1) * (C * (n + 1) ^ j + 2000 * (n + 1) ^ j) := Nat.mul_le_mul hs (Nat.add_le_add h hc)
    _ = _ := by rw [Nat.pow_succ (n + 1) j]; ring

private def sumBitsWithWork : List Bit → Counted Bit
  | [] => ⟨0, 1⟩
  | b :: bs =>
    let out := sumBitsWithWork bs
    ⟨b + out.value, out.work + 4⟩

private theorem sumBitsWithWork_spec (xs : List Bit) : sumBitsWithWork xs = ⟨xs.sum, 4 * xs.length + 1⟩ := by
  induction xs with
  | nil => rfl
  | cons b bs ih =>
    simp only [sumBitsWithWork, ih, List.sum_cons, List.length_cons]
    congr 1

private def pairingWithIndexWork (row column : Word n) : Counted Bit :=
  let products := Counted.listOfFnWithWork (fun i => ⟨word row i * word column i, 6 * (n + 1)⟩)
  let out := sumBitsWithWork products.value
  ⟨out.value, products.work + out.work⟩

private theorem pairingWithIndexWork_value (row column : Word n) :
    (pairingWithIndexWork row column).value = pairing row column := by
  simp only [pairingWithIndexWork, sumBitsWithWork_spec, Counted.listOfFnWithWork_value, pairing,
    List.finRange, List.map_ofFn, Function.comp_def]

private theorem pairingWithIndexWork_work_le (row column : Word n) :
    (pairingWithIndexWork row column).work ≤ 2100 * (n + 1) ^ 3 := by
  have hi : 6 * (n + 1) ≤ 6 * (n + 1) ^ 2 := Nat.mul_le_mul_left _ (Nat.le_self_pow (by decide) _)
  have hs : 4 * n + 1 ≤ 5 * (n + 1) ^ 3 :=
    (by omega : 4 * n + 1 ≤ 5 * (n + 1)).trans (Nat.mul_le_mul_left _ (Nat.le_self_pow (by decide) _))
  have ht := (Counted.listOfFnWithWork_work_le
    (fun i => (⟨word row i * word column i, 6 * (n + 1)⟩ : Counted Bit)) _ (fun _ => le_rfl)).trans
    (tableWork_power_le (m := n) le_rfl (by decide : 2 ≤ 2) hi)
  simp only [pairingWithIndexWork, sumBitsWithWork_spec, Counted.listOfFnWithWork_value, List.length_ofFn]
  exact (Nat.add_le_add ht hs).trans ((Nat.add_mul ..).symm.le.trans (Nat.mul_le_mul_right _ (by decide)))

private def scoreColumnsWithWork (row : Word n) (columns : Columns n k) : Counted (Word k) :=
  Counted.vectorOfFnWithWork fun i =>
    let result := pairingWithIndexWork row columns[i.val]
    ⟨result.value, result.work + 6 * (k + 1)⟩

private theorem scoreColumnsWithWork_value (row : Word n) (columns : Columns n k) :
    (scoreColumnsWithWork row columns).value = columns.map (pairing row) := by
  simp only [scoreColumnsWithWork, Counted.vectorOfFnWithWork_value, pairingWithIndexWork_value]
  apply Vector.ext
  intro j hj
  simp only [Vector.getElem_ofFn, Vector.getElem_map]

private theorem scoreColumnsWithWork_work_le (row : Word n) (columns : Columns n k) (hk : k ≤ n) :
    (scoreColumnsWithWork row columns).work ≤ 4200 * (n + 1) ^ 4 := by
  have hIndex : 6 * (k + 1) ≤ 6 * (n + 1) ^ 3 :=
    Nat.mul_le_mul_left _ ((Nat.add_le_add_right hk 1).trans (Nat.le_self_pow (by decide) _))
  unfold scoreColumnsWithWork
  have hw := Counted.vectorOfFnWithWork_work_le
    (fun i => (⟨(pairingWithIndexWork row columns[i.val]).value,
      (pairingWithIndexWork row columns[i.val]).work + 6 * (k + 1)⟩ : Counted Bit)) (2106 * (n + 1) ^ 3)
    (fun i => (Nat.add_le_add (pairingWithIndexWork_work_le row columns[i.val]) hIndex).trans_eq (Nat.add_mul ..).symm)
  exact hw.trans ((tableWork_power_le hk (by decide : 2 ≤ 3) (Nat.le_refl (2106 * (n + 1) ^ 3))).trans
    (Nat.mul_le_mul_right _ (by decide)))

private def firstTrue {P : Type} : List (P × Bool) → Counted (Option P)
  | [] => ⟨none, 1⟩
  | (i, test) :: xs =>
    if test then ⟨some i, 3⟩ else
      let rest := firstTrue xs
      ⟨rest.value, rest.work + 3⟩

private theorem firstTrue_ofFn_value {P : Type} (tag : Fin k → P) (test : Fin k → Bool) :
    (firstTrue (List.ofFn fun i => (tag i, test i))).value = (Fin.find? test).map tag := by
  induction k with
  | zero => simp [firstTrue]
  | succ k ih =>
    rw [List.ofFn_succ, Fin.find?_succ]
    by_cases h : test 0
    · simp [firstTrue, h]
    · simp only [firstTrue, if_neg h, ih, Option.map_map, Function.comp_def]

private theorem firstTrue_work_le {P : Type} (xs : List (P × Bool)) :
    (firstTrue xs).work ≤ 3 * (xs.length + 1) := by
  induction xs with
  | nil => simp [firstTrue]
  | cons x xs ih =>
    rcases x with ⟨i, test⟩
    cases test <;> simp only [firstTrue, Bool.false_eq_true, if_false, if_true, List.length_cons] <;> omega

private def selectPivotWithWork (values : Word k) : Counted (Option (Fin k)) :=
  let flags := Counted.listOfFnWithWork (fun i => ⟨(i, decide (word values i ≠ 0)), 6 * (k + 1)⟩)
  let pivot := firstTrue flags.value
  ⟨pivot.value, flags.work + pivot.work⟩

private theorem selectPivotWithWork_value (values : Word k) :
    (selectPivotWithWork values).value = Fin.find? (fun i : Fin k => decide (values[i.val] ≠ 0)) := by
  simp only [selectPivotWithWork, Counted.listOfFnWithWork_value, firstTrue_ofFn_value, word]
  change Option.map id (Fin.find? _) = _
  rw [Option.map_id]
  rfl

private theorem selectPivotWithWork_work_le (values : Word k) (hk : k ≤ n) :
    (selectPivotWithWork values).work ≤ 2100 * (n + 1) ^ 3 := by
  let flags := Counted.listOfFnWithWork
    (fun i => (⟨(i, decide (word values i ≠ 0)), 6 * (k + 1)⟩ : Counted (Fin k × Bool)))
  have hSize := Nat.add_le_add_right hk 1
  have hFlags : flags.work ≤ 2006 * (n + 1) ^ 3 :=
    (Counted.listOfFnWithWork_work_le _ _ (fun _ => Nat.le_refl (6 * (k + 1)))).trans
      (tableWork_power_le hk (by decide : 2 ≤ 2)
        (Nat.mul_le_mul_left 6 (hSize.trans (Nat.le_self_pow (by decide) _))))
  have hLen : flags.value.length = k := by simp [flags]
  have hScan : (firstTrue flags.value).work ≤ 3 * (n + 1) ^ 3 :=
    (firstTrue_work_le _).trans (Nat.mul_le_mul_left _
      ((Nat.add_le_add_right (hLen.le.trans hk) 1).trans (Nat.le_self_pow (by decide) _)))
  exact (Nat.add_le_add hFlags hScan).trans ((Nat.add_mul ..).symm.le.trans (Nat.mul_le_mul_right _ (by decide)))

private theorem measuredCapacity (size : ℕ) : size < 2 ^ (ordinalWidthWithWork size).value := by
  rw [ordinalWidthWithWork_value]
  exact Nat.le_pow_clog (by decide) _

private theorem skipAbove_toNat (p : Fin (k + 1)) (i : Fin k) {w : ℕ} (lhs rhs : BitVec w)
    (hi : lhs.toNat = i.val) (hp : rhs.toNat = p.val) (hw : k + 1 < 2 ^ w) :
    (if (lessWithWork lhs rhs).value then lhs else (addSub false lhs 1).value).toNat = (p.succAbove i).val := by
  have hInc : lhs.toNat + 1 < 2 ^ w := by
    rw [hi]
    exact ((Nat.succ_le_of_lt i.isLt).trans (Nat.le_succ k)).trans_lt hw
  simp only [lessWithWork_value_toNat, hi, hp, decide_eq_true_eq]
  by_cases h : i.val < p.val
  · rw [if_pos h, Fin.succAbove_of_castSucc_lt p i h]
    exact hi
  · rw [if_neg h, Fin.succAbove_of_le_castSucc p i (Nat.le_of_not_gt h), increment_toNat lhs hInc, hi]
    rfl

/-- Skip the pivot with a binary comparison and increment at the measured width. -/
private def skipAboveWithWork (p : Fin (k + 1)) (i : Fin k) : Counted (Fin (k + 1)) :=
  let width := ordinalWidthWithWork (k + 1)
  let lhs := copyWordWithWork width.value i.val
  let rhs := copyWordWithWork width.value p.val
  let before := lessWithWork lhs.value rhs.value
  let after := addSub false lhs.value 1
  let chosen := if before.value then lhs.value else after.value
  ⟨⟨chosen.toNat, by
    rw [skipAbove_toNat p i lhs.value rhs.value (copyFinite_toNat i.castSucc) (copyFinite_toNat p) (measuredCapacity _)]
    exact (p.succAbove i).isLt⟩,
    width.work + lhs.work + rhs.work + before.work + after.work + 3⟩

private theorem skipAboveWithWork_value (p : Fin (k + 1)) (i : Fin k) :
    (skipAboveWithWork p i).value = p.succAbove i :=
  Fin.ext (skipAbove_toNat p i _ _ (copyFinite_toNat i.castSucc) (copyFinite_toNat p) (measuredCapacity _))

private theorem skipAboveWithWork_work_le (p : Fin (k + 1)) (i : Fin k) :
    (skipAboveWithWork p i).work ≤ 60 * (k + 2) ^ 2 := by
  let width := ordinalWidthWithWork (k + 1)
  let w := width.value
  have hs : w + 1 ≤ k + 2 := Nat.add_le_add_right (ordinalWidth_le_size _) 1
  simp only [skipAboveWithWork, copyWordWithWork_work, lessWithWork_work, addSub_work]
  change width.work + 2 * w + 2 * w + (12 * w + 1) + 12 * w + 3 ≤ _
  calc
    _ ≤ 16 * (w + 1) ^ 2 + 2 * w + 2 * w + (12 * w + 1) + 12 * w + 3 :=
      Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right
        (Nat.add_le_add_right (ordinalWidthWithWork_work_le _) _) _) _) _) _
    _ ≤ 60 * (w + 1) ^ 2 := by nlinarith
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hs 2)

private def copyCoordinateWithWork (i : Fin n) : Counted (Fin n) :=
  let width := ordinalWidthWithWork n
  let word := copyWordWithWork width.value i.val
  ⟨⟨word.value.toNat, (copyFinite_toNat i).symm ▸ i.isLt⟩, width.work + word.work + 6 * (width.value + 1)⟩

private theorem copyCoordinateWithWork_value (i : Fin n) : (copyCoordinateWithWork i).value = i :=
  Fin.ext (copyFinite_toNat i)

private theorem copyCoordinateWithWork_work_le (i : Fin n) : (copyCoordinateWithWork i).work ≤ 30 * (n + 1) ^ 2 := by
  let width := ordinalWidthWithWork n
  let w := width.value
  have hwidth : w + 1 ≤ n + 1 := Nat.add_le_add_right (ordinalWidth_le_size _) 1
  simp only [copyCoordinateWithWork, copyWordWithWork_work]
  change width.work + 2 * w + 6 * (w + 1) ≤ _
  calc
    _ ≤ 16 * (w + 1) ^ 2 + 2 * w + 6 * (w + 1) :=
      Nat.add_le_add_right (Nat.add_le_add_right (ordinalWidthWithWork_work_le _) _) _
    _ ≤ 30 * (w + 1) ^ 2 := by nlinarith
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hwidth 2)

private def updateColumnWithWork (columns : Columns n (k + 1)) (values : Word (k + 1))
    (p j : Fin (k + 1)) : Counted (Word n) :=
  Counted.vectorOfFnWithWork fun i =>
    ⟨columns[j.val][i.val] - values[j.val] * columns[p.val][i.val], 12 * (n + 1) + 6 * (k + 2)⟩

private theorem updateColumnWithWork_work_le (columns : Columns n (k + 1)) (values : Word (k + 1))
    (p j : Fin (k + 1)) (hk : k + 1 ≤ n) : (updateColumnWithWork columns values p j).work ≤ 2020 * (n + 1) ^ 3 := by
  have h : 12 * (n + 1) + 6 * (k + 2) ≤ 20 * (n + 1) ^ 2 := calc
    _ ≤ 12 * (n + 1) + 6 * (n + 1) := Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.add_le_add_right hk 1)) _
    _ ≤ 20 * (n + 1) := by omega
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.le_self_pow (by decide) _)
  unfold updateColumnWithWork
  exact (Counted.vectorOfFnWithWork_work_le _ _ (fun _ => Nat.le_refl (12 * (n + 1) + 6 * (k + 2)))).trans
    (tableWork_power_le le_rfl (by decide : 2 ≤ 2) h)

private def updateColumnsWithIndexWork (columns : Columns n (k + 1)) (values : Word (k + 1))
    (p : Fin (k + 1)) : Counted (Columns n k) :=
  Counted.vectorOfFnWithWork fun i => do
    let j ← skipAboveWithWork p i
    updateColumnWithWork columns values p j

private theorem updateColumnsWithIndexWork_value (columns : Columns n (k + 1)) (values : Word (k + 1))
    (p : Fin (k + 1)) : (updateColumnsWithIndexWork columns values p).value = erasePivot columns values p := by
  simp only [updateColumnsWithIndexWork, Counted.vectorOfFnWithWork_value, Counted.bind_value,
    skipAboveWithWork_value, updateColumnWithWork, erasePivot]

private theorem updateColumnsWithIndexWork_work_le (columns : Columns n (k + 1)) (values : Word (k + 1))
    (p : Fin (k + 1)) (hk : k + 1 ≤ n) :
    (updateColumnsWithIndexWork columns values p).work ≤ 4200 * (n + 1) ^ 4 := by
  have hSkip (i : Fin k) : (skipAboveWithWork p i).work ≤ 60 * (n + 1) ^ 3 :=
    (skipAboveWithWork_work_le p i).trans (Nat.mul_le_mul_left _
      ((Nat.pow_le_pow_left (Nat.add_le_add_right hk 1) 2).trans (Nat.pow_le_pow_right (Nat.succ_pos n) (by decide))))
  have hw (i : Fin k) : ((skipAboveWithWork p i) >>= updateColumnWithWork columns values p).work ≤ 2080 * (n + 1) ^ 3 :=
    (Nat.add_le_add (hSkip i) (updateColumnWithWork_work_le columns values p _ hk)).trans_eq (Nat.add_mul ..).symm
  unfold updateColumnsWithIndexWork
  exact ((Counted.vectorOfFnWithWork_work_le _ _ hw).trans
    (tableWork_power_le ((Nat.le_succ k).trans hk) (by decide : 2 ≤ 3) (Nat.le_refl (2080 * (n + 1) ^ 3)))).trans
    (Nat.mul_le_mul_right _ (by decide))

private def moveFreeWithIndexWork (free : Vector (Fin n) (k + 1)) (p : Fin (k + 1)) : Counted (Vector (Fin n) k) :=
  Counted.vectorOfFnWithWork fun i => do
    let j ← skipAboveWithWork p i
    let coordinate := copyCoordinateWithWork free[j.val]
    ⟨coordinate.value, coordinate.work + 6 * (k + 2)⟩

private theorem moveFreeWithIndexWork_value (free : Vector (Fin n) (k + 1)) (p : Fin (k + 1)) :
    (moveFreeWithIndexWork free p).value = Vector.ofFn (fun i => free[(p.succAbove i).val]) := by
  simp only [moveFreeWithIndexWork, Counted.vectorOfFnWithWork_value, Counted.bind_value,
    skipAboveWithWork_value, copyCoordinateWithWork_value]

private theorem moveFreeWithIndexWork_work_le (free : Vector (Fin n) (k + 1)) (p : Fin (k + 1)) (hk : k + 1 ≤ n) :
    (moveFreeWithIndexWork free p).work ≤ 2100 * (n + 1) ^ 3 := by
  have hs (i : Fin k) : (skipAboveWithWork p i).work ≤ 60 * (n + 1) ^ 2 :=
    (skipAboveWithWork_work_le p i).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.add_le_add_right hk 1) 2))
  have hi : 6 * (k + 2) ≤ 10 * (n + 1) ^ 2 := calc
    _ ≤ 6 * (n + 1) := Nat.mul_le_mul_left _ (Nat.add_le_add_right hk 1)
    _ ≤ 10 * (n + 1) := Nat.mul_le_mul_right _ (by decide)
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.le_self_pow (by decide) _)
  unfold moveFreeWithIndexWork
  apply (Counted.vectorOfFnWithWork_work_le _ (100 * (n + 1) ^ 2) ?_).trans
    (tableWork_power_le ((Nat.le_succ k).trans hk) (by decide : 2 ≤ 2) (Nat.le_refl (100 * (n + 1) ^ 2)))
  intro i
  simp only [Counted.bind_work]
  exact (Nat.add_le_add (hs i) (Nat.add_le_add (copyCoordinateWithWork_work_le _) hi)).trans_eq (by ring)

private def diagonalBitWithWork (i j : Fin n) : Counted Bit :=
  let width := ordinalWidthWithWork n
  let lhs := copyWordWithWork width.value i.val
  let rhs := copyWordWithWork width.value j.val
  let lt := lessWithWork lhs.value rhs.value
  let gt := lessWithWork rhs.value lhs.value
  ⟨if lt.value || gt.value then 0 else 1, width.work + lhs.work + rhs.work + lt.work + gt.work + 3⟩

private theorem diagonalBitWithWork_value (i j : Fin n) : (diagonalBitWithWork i j).value = if i = j then 1 else 0 := by
  simp only [diagonalBitWithWork, lessWithWork_value_toNat, copyFinite_toNat]
  by_cases hij : i.val < j.val
  · have hn : i ≠ j := fun he => Nat.ne_of_lt hij (congrArg Fin.val he)
    simp [hij, hn]
  · by_cases hji : j.val < i.val
    · have hn : i ≠ j := fun he => Nat.ne_of_lt hji (congrArg Fin.val he.symm)
      simp [hij, hji, hn]
    · have he : i = j := Fin.ext (by omega)
      simp [he]

private theorem diagonalBitWithWork_work_le (i j : Fin n) : (diagonalBitWithWork i j).work ≤ 60 * (n + 1) ^ 2 := by
  let width := ordinalWidthWithWork n
  let w := width.value
  have hw : w + 1 ≤ n + 1 := Nat.add_le_add_right (ordinalWidth_le_size _) 1
  have hm : width.work ≤ 16 * (w + 1) ^ 2 := ordinalWidthWithWork_work_le _
  simp only [diagonalBitWithWork, copyWordWithWork_work, lessWithWork_work]
  change width.work + 2 * w + 2 * w + (12 * w + 1) + (12 * w + 1) + 3 ≤ _
  calc
    _ ≤ 60 * (w + 1) ^ 2 := by nlinarith
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hw 2)

/-- Count the work of initializing the unit columns and their coordinate labels. -/
def initialWithIndexWork (n : ℕ) : Counted (State n) :=
  let columns := Counted.vectorOfFnWithWork fun j => Counted.vectorOfFnWithWork (fun i => diagonalBitWithWork i j)
  let free := Counted.vectorOfFnWithWork (copyCoordinateWithWork (n := n))
  ⟨⟨n, columns.value, free.value⟩, columns.work + free.work⟩

theorem initialWithIndexWork_value (n : ℕ) : (initialWithIndexWork n).value = initial n := by
  simp only [initialWithIndexWork, Counted.vectorOfFnWithWork_value, diagonalBitWithWork_value,
    copyCoordinateWithWork_value, initial, unitColumns]
  rfl

theorem initialWithIndexWork_work_le (n : ℕ) : (initialWithIndexWork n).work ≤ 7000 * (n + 1) ^ 4 := by
  have hd (j : Fin n) : (Counted.vectorOfFnWithWork (fun i => diagonalBitWithWork i j)).work ≤ 2060 * (n + 1) ^ 3 :=
    (Counted.vectorOfFnWithWork_work_le _ _ (fun i => diagonalBitWithWork_work_le i j)).trans
      (tableWork_power_le le_rfl (by decide : 2 ≤ 2) (Nat.le_refl (60 * (n + 1) ^ 2)))
  have hc := (Counted.vectorOfFnWithWork_work_le _ _ hd).trans
    (tableWork_power_le le_rfl (by decide : 2 ≤ 3) (Nat.le_refl (2060 * (n + 1) ^ 3)))
  have hf : (Counted.vectorOfFnWithWork (copyCoordinateWithWork (n := n))).work ≤ 2030 * (n + 1) ^ 4 :=
    ((Counted.vectorOfFnWithWork_work_le _ _ copyCoordinateWithWork_work_le).trans
      (tableWork_power_le le_rfl (by decide : 2 ≤ 2) (Nat.le_refl (30 * (n + 1) ^ 2)))).trans
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (Nat.succ_pos n) (by decide)))
  exact (Nat.add_le_add hc hf).trans ((Nat.add_mul ..).symm.le.trans (Nat.mul_le_mul_right _ (by decide)))

private def stepFromPivot (columns : Columns n (k + 1)) (values : Word (k + 1))
    (free : Vector (Fin n) (k + 1)) (pivot : Option (Fin (k + 1))) (work : ℕ) : Counted (State n) :=
  match pivot with
  | none => ⟨⟨k + 1, columns, free⟩, work⟩
  | some p =>
    let updated := updateColumnsWithIndexWork columns values p
    let coordinates := moveFreeWithIndexWork free p
    ⟨⟨k, updated.value, coordinates.value⟩, work + updated.work + coordinates.work⟩

private theorem stepFromPivot_value (columns : Columns n (k + 1)) (values : Word (k + 1))
    (free : Vector (Fin n) (k + 1)) (pivot : Option (Fin (k + 1))) (work : ℕ) :
    (stepFromPivot columns values free pivot work).value =
      let out : RowReduction n (k + 1) := match pivot with
        | none => ⟨k + 1, columns, Function.Embedding.refl _⟩
        | some p => ⟨k, erasePivot columns values p, ⟨p.succAbove, p.succAbove_right_injective⟩⟩
      ⟨out.size, out.columns, Vector.ofFn fun i => free[(out.retained i).val]⟩ := by
  cases pivot with
  | none =>
    change (⟨k + 1, columns, free⟩ : State n) = ⟨k + 1, columns, Vector.ofFn fun i => free[i.val]⟩
    rw [Vector.ofFn_getElem]
  | some p =>
    simp only [stepFromPivot, updateColumnsWithIndexWork_value, moveFreeWithIndexWork_value]
    rfl

private def stepSizedWithIndexWork (row : Word n) : {k : ℕ} → Columns n k → Vector (Fin n) k → Counted (State n)
  | 0, columns, free => ⟨⟨0, columns, free⟩, 6 * (n + 1)⟩
  | _k + 1, columns, free =>
    let values := scoreColumnsWithWork row columns
    let pivot := selectPivotWithWork values.value
    stepFromPivot columns values.value free pivot.value (values.work + pivot.work + 6 * (n + 1))

private theorem stepSizedWithIndexWork_value (row : Word n) (columns : Columns n k) (free : Vector (Fin n) k) :
    (stepSizedWithIndexWork row columns free).value = step ⟨k, columns, free⟩ row := by
  cases k with
  | zero =>
    change (⟨0, columns, free⟩ : State n) = ⟨0, columns, Vector.ofFn fun i => free[i.val]⟩
    rw [Vector.ofFn_getElem]
  | succ k =>
    simp only [stepSizedWithIndexWork, stepFromPivot_value, step, eliminate, scoreColumnsWithWork_value,
      selectPivotWithWork_value]
    rfl

/-- Uniform work per row for elimination with binary indexing. -/
def indexedRowWork (n : ℕ) : ℕ := 20000 * (n + 1) ^ 4

private theorem stepSizedWithIndexWork_work_le (row : Word n) (columns : Columns n k)
    (free : Vector (Fin n) k) (hk : k ≤ n) :
    (stepSizedWithIndexWork row columns free).work + 1 ≤ indexedRowWork n := by
  let W := (n + 1) ^ 4
  have h₁ : 1 ≤ W := Nat.pow_pos (Nat.succ_pos n)
  have hmeta : 6 * (n + 1) ≤ 6 * W := Nat.mul_le_mul_left _ (Nat.le_self_pow (by decide) _)
  cases k with
  | zero =>
    change 6 * (n + 1) + 1 ≤ 20000 * W
    omega
  | succ k =>
    let values := scoreColumnsWithWork row columns
    let pivot := selectPivotWithWork values.value
    have hScore : values.work ≤ 4200 * W := scoreColumnsWithWork_work_le row columns hk
    have hLift : (n + 1) ^ 3 ≤ W := Nat.pow_le_pow_right (Nat.succ_pos n) (by decide)
    have hPivot : pivot.work ≤ 2100 * W :=
      (selectPivotWithWork_work_le values.value hk).trans (Nat.mul_le_mul_left _ hLift)
    change (match pivot.value with
      | none => ⟨⟨k + 1, columns, free⟩, values.work + pivot.work + 6 * (n + 1)⟩
      | some p => ⟨⟨k, (updateColumnsWithIndexWork columns values.value p).value,
          (moveFreeWithIndexWork free p).value⟩, values.work + pivot.work + 6 * (n + 1) +
          (updateColumnsWithIndexWork columns values.value p).work + (moveFreeWithIndexWork free p).work⟩ :
      Counted (State n)).work + 1 ≤ 20000 * W
    cases hp : pivot.value with
    | none =>
      change values.work + pivot.work + 6 * (n + 1) + 1 ≤ 20000 * W
      omega
    | some p =>
      have hColumns : (updateColumnsWithIndexWork columns values.value p).work ≤ 4200 * W :=
        updateColumnsWithIndexWork_work_le columns values.value p hk
      have hCoords : (moveFreeWithIndexWork free p).work ≤ 2100 * W :=
        (moveFreeWithIndexWork_work_le free p hk).trans (Nat.mul_le_mul_left _ hLift)
      change values.work + pivot.work + 6 * (n + 1) + (updateColumnsWithIndexWork columns values.value p).work +
        (moveFreeWithIndexWork free p).work + 1 ≤ 20000 * W
      omega

private def reduceStepWithIndexWork (acc : Counted (State n)) (row : Word n) : Counted (State n) :=
  let next := stepSizedWithIndexWork row acc.value.columns acc.value.free
  ⟨next.value, acc.work + (next.work + 1)⟩

/-- Ordered row elimination with the measured column and coordinate operations. -/
def reduceWithIndexWork (rows : List (Word n)) (state : State n) : Counted (State n) :=
  rows.foldl reduceStepWithIndexWork (pure state)

theorem reduceWithIndexWork_value (rows : List (Word n)) (state : State n) :
    (reduceWithIndexWork rows state).value = reduce rows state := by
  have h (xs : List (Word n)) (acc : Counted (State n)) :
      (xs.foldl reduceStepWithIndexWork acc).value = reduce xs acc.value := by
    induction xs generalizing acc with
    | nil => rfl
    | cons row xs ih =>
      simp only [List.foldl_cons, ih, reduceStepWithIndexWork, stepSizedWithIndexWork_value, reduce]
  exact h rows (pure state)

theorem reduceWithIndexWork_work_le (rows : List (Word n)) (state : State n) (hsize : state.size ≤ n) :
    (reduceWithIndexWork rows state).work ≤ rows.length * indexedRowWork n := by
  have h (xs : List (Word n)) (acc : Counted (State n)) (hm : acc.value.size ≤ n) :
      (xs.foldl reduceStepWithIndexWork acc).work ≤ acc.work + xs.length * indexedRowWork n := by
    induction xs generalizing acc with
    | nil => simp
    | cons row xs ih =>
      let next := reduceStepWithIndexWork acc row
      have hs : next.value.size ≤ n := by
        simp only [next, reduceStepWithIndexWork, stepSizedWithIndexWork_value]
        exact (step_size_le acc.value row).trans hm
      have hw : next.work ≤ acc.work + indexedRowWork n :=
        Nat.add_le_add_left (stepSizedWithIndexWork_work_le row acc.value.columns acc.value.free hm) _
      change (xs.foldl reduceStepWithIndexWork next).work ≤ _
      exact (ih next hs).trans ((Nat.add_le_add_right hw _).trans_eq (by
        simp only [List.length_cons, Nat.succ_mul]; omega))
  simpa only [reduceWithIndexWork, Counted.pure_work, Nat.zero_add] using h rows (pure state) hsize

end QLDPCEncoding.BinaryKernelElimination
