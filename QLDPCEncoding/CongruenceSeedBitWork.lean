import QLDPCEncoding.BinaryWordWork
import QLDPCEncoding.CongruenceSeedAddresses

/-!
# Building the seed arithmetic at bit level

The eight address digits are stored in consecutive blocks. The counted
matrix routines copy those blocks, use fixed-width residue operations,
and recover the final diagonal entry by the same Horner recurrence as
the reference address arithmetic.
-/

namespace QLDPCEncoding.CongruenceSeed.SLThreeAddress

open BinaryWordWork (tabulate tabulate_spec tabulate_work)

variable {t : ℕ}

theorem ordinalDigit_testBit (x : Ordinal t) (i : Fin 8) (j : Fin t) :
    (ordinalDigits t x i).val.testBit j.val = x.val.testBit (t * i.val + j.val) := by
  change ((x.val / (2 ^ t) ^ i.val) % 2 ^ t).testBit j.val = _
  rw [← pow_mul, Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow]
  simp [j.isLt, Nat.add_comm]

private def packDigits (d : Digits t) : Counted (Ordinal t) :=
  BitVec.toFin <$> tabulate 1 fun i =>
    let p : Fin 8 × Fin t := finProdFinEquiv.symm i
    (d p.1).val.testBit p.2.val

private theorem packDigits_value (d : Digits t) : (packDigits d).value = (ordinalDigits t).symm d := by
  let x := (ordinalDigits t).symm d
  unfold packDigits
  rw [tabulate_spec _ _ (BitVec.ofFin x)]
  · rfl
  intro i
  let p : Fin 8 × Fin t := finProdFinEquiv.symm i
  have hi : t * p.1.val + p.2.val = i.val := by
    have hp : p.2.val + t * p.1.val = i.val := congrArg Fin.val (finProdFinEquiv.apply_symm_apply i)
    rw [Nat.add_comm, hp]
  change (d p.1).val.testBit p.2.val = x.val.testBit i.val
  calc
    _ = (ordinalDigits t x p.1).val.testBit p.2.val := by simp only [x, Equiv.apply_symm_apply]
    _ = _ := by rw [ordinalDigit_testBit, hi]

private theorem packDigits_work (d : Digits t) : (packDigits d).work = 2 * (8 * t) :=
  tabulate_work ..

private abbrev ResidueWord (t : ℕ) := BitVec (t + 1)
private abbrev Residue (t : ℕ) := Counted (ResidueWord t)
private abbrev WordMatrix (t : ℕ) := Matrix (Fin 3) (Fin 3) (ResidueWord t)

private def decode (x : ResidueWord t) : Coeff t := x.toNat

private theorem decode_add (x y : ResidueWord t) : decode (x + y) = decode x + decode y := by
  simp only [decode, BitVec.toNat_add, ZMod.natCast_mod, Nat.cast_add]

private theorem decode_sub (x y : ResidueWord t) : decode (x - y) = decode x - decode y := by
  apply eq_sub_of_add_eq
  rw [← decode_add, BitVec.sub_add_cancel]

private theorem decode_mul (x y : ResidueWord t) : decode (x * y) = decode x * decode y := by
  simp only [decode, BitVec.toNat_mul, ZMod.natCast_mod, Nat.cast_mul]

@[simp] private theorem decode_zero : decode (0 : ResidueWord t) = 0 := by
  change ((0 : ℕ) : Coeff t) = 0
  exact Nat.cast_zero

@[simp] private theorem decode_one : decode (1 : ResidueWord t) = 1 := by
  change (((1 % 2 ^ (t + 1) : ℕ)) : Coeff t) = 1
  rw [ZMod.natCast_mod, Nat.cast_one]

private theorem val_decode (x : ResidueWord t) : (decode x).val = x.toNat := by
  rw [decode, ZMod.val_natCast, Nat.mod_eq_of_lt x.isLt]

private def binary (operation : ResidueWord t → ResidueWord t → Residue t) (x y : Residue t) :
    Residue t :=
  let out := operation x.value y.value
  ⟨out.value, x.work + y.work + out.work⟩

local instance : Zero (Residue t) := ⟨pure 0⟩
local instance : One (Residue t) := ⟨pure 1⟩
local instance : Add (Residue t) := ⟨binary (BinaryWordWork.addSub false)⟩
local instance : Sub (Residue t) := ⟨binary (BinaryWordWork.addSub true)⟩
local instance : Mul (Residue t) := ⟨binary BinaryWordWork.multiply⟩
local instance : Neg (Residue t) := ⟨fun x => 0 - x⟩

@[simp] private theorem decode_add_value (x y : Residue t) : decode (x + y).value = decode x.value + decode y.value := by
  change decode (BinaryWordWork.addSub false x.value y.value).value = _
  simp [BinaryWordWork.addSub_value, decode_add]

@[simp] private theorem decode_sub_value (x y : Residue t) : decode (x - y).value = decode x.value - decode y.value := by
  change decode (BinaryWordWork.addSub true x.value y.value).value = _
  simp [BinaryWordWork.addSub_value, decode_sub]

@[simp] private theorem decode_mul_value (x y : Residue t) : decode (x * y).value = decode x.value * decode y.value := by
  change decode (BinaryWordWork.multiply x.value y.value).value = _
  rw [BinaryWordWork.multiply_value, decode_mul]

@[simp] private theorem decode_zero_value : decode (0 : Residue t).value = 0 := decode_zero
@[simp] private theorem decode_one_value : decode (1 : Residue t).value = 1 := decode_one
@[simp] private theorem decode_neg_value (x : Residue t) : decode (-x).value = -decode x.value := by
  change decode (0 - x).value = _
  simp

private def addWork (t : ℕ) := 12 * (t + 1)
private def mulWork (t : ℕ) := (4 * (t + 1) + 1) + (t + 1) * (16 * (t + 1) + 1)
private def operationWork (t : ℕ) := 17 * (t + 2) ^ 2

@[simp] private theorem add_work (x y : Residue t) : (x + y).work = x.work + y.work + addWork t := by
  change x.work + y.work + (BinaryWordWork.addSub false x.value y.value).work = _
  rw [BinaryWordWork.addSub_work, addWork]

@[simp] private theorem sub_work (x y : Residue t) : (x - y).work = x.work + y.work + addWork t := by
  change x.work + y.work + (BinaryWordWork.addSub true x.value y.value).work = _
  rw [BinaryWordWork.addSub_work, addWork]

@[simp] private theorem mul_work (x y : Residue t) : (x * y).work = x.work + y.work + mulWork t := by
  change x.work + y.work + (BinaryWordWork.multiply x.value y.value).work = _
  rw [BinaryWordWork.multiply_work, mulWork]

@[simp] private theorem zero_work : (0 : Residue t).work = 0 := rfl
@[simp] private theorem one_work : (1 : Residue t).work = 0 := rfl
@[simp] private theorem neg_work (x : Residue t) : (-x).work = x.work + addWork t := by
  change (0 - x).work = _
  simp

private theorem mulWork_le (t : ℕ) : mulWork t ≤ operationWork t := by
  simpa only [BinaryWordWork.multiply_work, mulWork, operationWork] using
    BinaryWordWork.multiply_work_le (0 : ResidueWord t) (0 : ResidueWord t)

private theorem addWork_le (t : ℕ) : addWork t ≤ operationWork t := by
  have ht : t + 1 ≤ (t + 2) ^ 2 := by
    rw [pow_two]
    exact (Nat.le_succ _).trans (Nat.le_mul_of_pos_right _ (by omega))
  exact Nat.mul_le_mul (by decide) ht

@[simp] private theorem decode_geometric (z : Residue t) (k : ℕ) :
    decode (geometric z k).value = geometric (decode z.value) k := by
  induction k with
  | zero => simp [geometric]
  | succ k ih => simp only [geometric, decode_add_value, decode_one_value, decode_mul_value, ih]

private theorem geometric_work_le (z : Residue t) (k : ℕ) :
    (geometric z k).work ≤ k * (z.work + 2 * operationWork t) := by
  induction k with
  | zero => simp [geometric]
  | succ k ih =>
    simp only [geometric, add_work, mul_work, one_work, Nat.zero_add]
    rw [Nat.succ_mul k (z.work + 2 * operationWork t)]
    have ha := addWork_le t
    have hm := mulWork_le t
    omega

private def freeEntry (x : Ordinal t) (i j : Fin 3) : Residue t :=
  if 3 * i.val + j.val < 8 then
    tabulate 2 fun b =>
      if b.val = 0 then decide (i = j)
      else x.val.testBit (t * (3 * i.val + j.val) + (b.val - 1))
  else pure (if i = j then 1 else 0)

private theorem freeEntry_decode (x : Ordinal t) (i j : Fin 3) :
    decode (freeEntry x i j).value = freeMatrix (ordinalDigits t x) i j := by
  by_cases h : 3 * i.val + j.val < 8
  · let index : Fin 8 := ⟨3 * i.val + j.val, h⟩
    let d := ordinalDigits t x index
    let v := (BitVec.ofFin d).concat (decide (i = j))
    have hb (b : Fin (t + 1)) :
        (if b.val = 0 then decide (i = j)
          else x.val.testBit (t * (3 * i.val + j.val) + (b.val - 1))) = v.getLsbD b.val := by
      change _ = ((BitVec.ofFin d).concat (decide (i = j))).getLsbD b.val
      rw [BitVec.getLsbD_concat]
      by_cases hz : b.val = 0
      · simp only [if_pos hz]
      · simp only [if_neg hz]
        have hpos : 1 ≤ b.val := Nat.pos_of_ne_zero hz
        have hlt : b.val - 1 + 1 < t + 1 := (Nat.sub_add_cancel hpos).symm ▸ b.isLt
        let k : Fin t := ⟨b.val - 1, Nat.lt_of_succ_lt_succ hlt⟩
        exact (ordinalDigit_testBit x index k).symm
    have ht : tabulate 2 (fun b : Fin (t + 1) =>
        if b.val = 0 then decide (i = j)
        else x.val.testBit (t * (3 * i.val + j.val) + (b.val - 1))) =
        ⟨v, 3 * (t + 1)⟩ :=
      tabulate_spec _ _ v (fun b => (hb b).trans (BitVec.getLsbD_eq_getElem b.isLt))
    simp only [freeEntry, if_pos h, ht, freeMatrix, dif_pos h]
    change decode v = (1 : Mat t) i j + ((2 * d.val : ℕ) : Coeff t)
    rw [decode, BitVec.toNat_concat, BitVec.toNat_ofFin, Nat.cast_add]
    by_cases he : i = j
    · subst j
      have hoff : (decide (i = i)).toNat = 1 := by simp
      rw [hoff, Nat.cast_one, Matrix.one_apply_eq, Nat.mul_comm d.val, add_comm]
    · have hoff : (decide (i = j)).toNat = 0 := by simp [he]
      rw [hoff, Nat.cast_zero, add_zero, Matrix.one_apply_ne he, zero_add, Nat.mul_comm d.val]
  · simp only [freeEntry, if_neg h, Counted.pure_value, freeMatrix, dif_neg h, add_zero]
    by_cases he : i = j
    · rw [if_pos he, Matrix.one_apply, if_pos he]
      exact decode_one
    · rw [if_neg he, Matrix.one_apply, if_neg he]
      exact decode_zero

private theorem freeEntry_work_le (x : Ordinal t) (i j : Fin 3) :
    (freeEntry x i j).work ≤ 3 * (t + 1) := by
  unfold freeEntry
  split <;> simp [tabulate_work]

private def liftMatrix (M : WordMatrix t) : Matrix (Fin 3) (Fin 3) (Residue t) :=
  fun i j => pure (M i j)

private def correction (M : WordMatrix t) : Residue t :=
  let C := liftMatrix M
  C 2 2 + (1 - determinant C) * geometric (1 - cofactor C) (t + 1)

private theorem correction_decode (M : WordMatrix t) :
    let C : Mat t := fun i j => decode (M i j)
    decode (correction M).value = C 2 2 + (1 - determinant C) * oddInverse (cofactor C) := by
  simp [correction, liftMatrix, determinant, cofactor, oddInverse]

private theorem correction_work_le (M : WordMatrix t) :
    (correction M).work ≤ (19 + 6 * (t + 1)) * operationWork t := by
  let C := liftMatrix M
  let B := operationWork t
  have hm : mulWork t ≤ B := mulWork_le t
  have ha : addWork t ≤ B := addWork_le t
  have hd : (determinant C).work ≤ 16 * B := by
    simp only [C, liftMatrix, determinant, cofactor, mul_work, sub_work, add_work, Counted.pure_work]
    omega
  let z : Residue t := 1 - cofactor C
  have hz : z.work ≤ 4 * B := by
    simp only [z, C, liftMatrix, cofactor, sub_work, mul_work, one_work, Counted.pure_work]
    omega
  have hg := geometric_work_le z (t + 1)
  have hgeometric : (geometric z (t + 1)).work ≤ (t + 1) * (6 * B) :=
    hg.trans (Nat.mul_le_mul_left _ (by omega))
  change (C 2 2 + (1 - determinant C) * geometric z (t + 1)).work ≤ (19 + 6 * (t + 1)) * B
  have hzero : (C 2 2).work = 0 := rfl
  simp only [add_work, mul_work, sub_work, one_work, hzero, Nat.zero_add]
  rw [show (19 + 6 * (t + 1)) * B = 19 * B + (t + 1) * (6 * B) by ring]
  omega

private def matrixWithWork (x : Ordinal t) : Counted (WordMatrix t) := do
  let free ← Counted.vector (fun i => Counted.vector (freeEntry x i))
  let M : WordMatrix t := fun i j => free[i.val][j.val]
  let z ← correction M
  pure (fun i j => if i = 2 ∧ j = 2 then z else M i j)

private theorem matrixWithWork_decode (x : Ordinal t) (i j : Fin 3) :
    decode ((matrixWithWork x).value i j) = (ordinalEquiv t x).val.val i j := by
  let d := ordinalDigits t x
  let free := Counted.vector (fun i => Counted.vector (freeEntry x i))
  let M : WordMatrix t := fun i j => free.value[i.val][j.val]
  have hM : (fun i j => decode (M i j)) = freeMatrix d := by
    funext i j
    simp only [M, free, Counted.vector_get, freeEntry_decode, d]
  change decode (if i = 2 ∧ j = 2 then (correction M).value else M i j) = (toGroup d).val.val i j
  rw [toGroup_entry]
  split
  · rw [correction_decode]
    simp only [hM, show decode (M 2 2) = freeMatrix d 2 2 from congrFun (congrFun hM 2) 2]
  · exact congrFun (congrFun hM i) j

private abbrev matrixBudget (t : ℕ) :=
  27 * (t + 1) + (19 + 6 * (t + 1)) * operationWork t

private theorem matrixWithWork_work_le (x : Ordinal t) : (matrixWithWork x).work ≤ matrixBudget t := by
  have h := Counted.vector_work_le (fun i => Counted.vector (freeEntry x i)) (9 * (t + 1))
    (fun i => (Counted.vector_work_le _ _ (freeEntry_work_le x i)).trans_eq (by ring))
  simp only [matrixWithWork, Counted.bind_work]
  refine Nat.add_le_add (h.trans_eq ?_) (correction_work_le _)
  ring

private def digitRow (i : Fin 8) : Fin 3 := ⟨i.val / 3, by omega⟩
private def digitColumn (i : Fin 8) : Fin 3 := ⟨i.val % 3, by omega⟩

private def matrixDigit (M : Matrix (Fin 3) (Fin 3) (Residue t)) (i : Fin 8) : Counted (Fin (2 ^ t)) := do
  let p := digitRow i
  let q := digitColumn i
  let v ← M p q - (if p = q then 1 else 0)
  BitVec.toFin <$> tabulate 1 (fun b : Fin t => v.getLsbD (b.val + 1))

private theorem matrixDigit_value (M : Matrix (Fin 3) (Fin 3) (Residue t)) (i : Fin 8) :
    (matrixDigit M i).value.val =
      (decode (M (digitRow i) (digitColumn i)).value - (1 : Mat t) (digitRow i) (digitColumn i)).val / 2 := by
  let p := digitRow i
  let q := digitColumn i
  let v := (M p q - (if p = q then 1 else 0)).value
  have hvalue : decode v = decode (M p q).value - (1 : Mat t) p q := by
    dsimp only [v, decode_sub_value]
    rw [decode_sub_value, Matrix.one_apply]
    by_cases h : p = q <;> simp [h]
  have hbits (b : Fin t) : v.getLsbD (b.val + 1) = ((v >>> 1).setWidth t)[b.val] := by
    rw [← BitVec.getLsbD_eq_getElem b.isLt, BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight]
    simp [b.isLt, Nat.add_comm]
  have hv : (v >>> 1).toNat < 2 ^ t := by
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, pow_one, Nat.div_lt_iff_lt_mul (by decide)]
    simpa only [pow_succ] using v.isLt
  change (BitVec.toFin <$> tabulate 1 (fun b : Fin t => v.getLsbD (b.val + 1))).value.val =
    (decode (M p q).value - (1 : Mat t) p q).val / 2
  rw [tabulate_spec _ _ _ hbits, ← hvalue]
  change ((v >>> 1).setWidth t).toNat = (decode v).val / 2
  rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt hv, val_decode, BitVec.toNat_ushiftRight,
    Nat.shiftRight_eq_div_pow, pow_one]

private theorem matrixDigit_work_le (M : Matrix (Fin 3) (Fin 3) (Residue t)) (i : Fin 8) (K : ℕ)
    (h : ∀ p q, (M p q).work ≤ K) :
    (matrixDigit M i).work ≤ K + operationWork t + 2 * t := by
  let p := digitRow i
  let q := digitColumn i
  have hlocal : (if p = q then (1 : Residue t) else 0).work = 0 := by split <;> rfl
  change (M p q - (if p = q then 1 else 0)).work +
    (tabulate 1 (fun b : Fin t => (M p q - (if p = q then 1 else 0)).value.getLsbD
      (b.val + 1))).work ≤ _
  rw [sub_work, hlocal, tabulate_work]
  exact Nat.add_le_add (Nat.add_le_add (h p q) (addWork_le t)) (Nat.le_refl _)

private def packMatrix (M : Matrix (Fin 3) (Fin 3) (Residue t)) : Counted (Ordinal t) := do
  let d ← Counted.vector (matrixDigit M)
  packDigits (fun i => d[i.val])

private theorem packMatrix_value (M : Matrix (Fin 3) (Fin 3) (Residue t)) (g : Group (Fin 3) t)
    (h : ∀ i j, decode (M i j).value = g.val.val i j) :
    (packMatrix M).value = (ordinalDigits t).symm (ofGroup g) := by
  simp only [packMatrix, Counted.bind_value, packDigits_value, Counted.vector_get]
  apply congrArg (ordinalDigits t).symm
  funext i
  apply Fin.ext
  rw [matrixDigit_value, h]
  rfl

private theorem packMatrix_work_le (M : Matrix (Fin 3) (Fin 3) (Residue t)) (K : ℕ)
    (h : ∀ i j, (M i j).work ≤ K) :
    (packMatrix M).work ≤ 8 * (K + operationWork t + 2 * t) + 2 * (8 * t) := by
  simp only [packMatrix, Counted.bind_work, packDigits_work]
  exact Nat.add_le_add_right (Counted.vector_work_le _ _ (fun i => matrixDigit_work_le M i K h)) _

private theorem product_work_le (M N : WordMatrix t) (i j : Fin 3) :
    (product (liftMatrix M) (liftMatrix N) i j).work ≤ 5 * operationWork t := by
  simp only [product, liftMatrix, add_work, mul_work, Counted.pure_work]
  have ha := addWork_le t
  have hm := mulWork_le t
  omega

private theorem adjugate_work_le (M : WordMatrix t) (i j : Fin 3) :
    (adjugate (liftMatrix M) i j).work ≤ 5 * operationWork t := by
  have ha := addWork_le t
  have hm := mulWork_le t
  fin_cases i <;> fin_cases j <;> simp [adjugate, liftMatrix] <;> omega

/-- Compute a table entry by binary matrix multiplication and address packing. -/
def ordinalMultiplyWithWork (x y : Ordinal t) : Counted (Ordinal t) := do
  let M ← matrixWithWork x
  let N ← matrixWithWork y
  packMatrix (product (liftMatrix M) (liftMatrix N))

/-- Compute a table entry by binary cofactor inversion and address packing. -/
def ordinalInvertWithWork (x : Ordinal t) : Counted (Ordinal t) := do
  let M ← matrixWithWork x
  packMatrix (adjugate (liftMatrix M))

theorem ordinalMultiplyWithWork_value (x y : Ordinal t) :
    (ordinalMultiplyWithWork x y).value = ordinalMultiply x y := by
  simp only [ordinalMultiplyWithWork, Counted.bind_value, ordinalMultiply, multiply_eq]
  apply packMatrix_value
  intro i j
  change decode (product (liftMatrix (matrixWithWork x).value) (liftMatrix (matrixWithWork y).value) i j).value =
    ((ordinalEquiv t x).val.val * (ordinalEquiv t y).val.val) i j
  rw [← product_eq_mul]
  simp only [product, decode_add_value, decode_mul_value, liftMatrix, Counted.pure_value, matrixWithWork_decode]

theorem ordinalInvertWithWork_value (x : Ordinal t) :
    (ordinalInvertWithWork x).value = ordinalInvert x := by
  simp only [ordinalInvertWithWork, Counted.bind_value, ordinalInvert, invert_eq]
  apply packMatrix_value
  intro i j
  change decode (adjugate (liftMatrix (matrixWithWork x).value) i j).value = ((ordinalEquiv t x)⁻¹).val.val i j
  rw [← adjugate_eq_inv]
  fin_cases i <;> fin_cases j <;> simp [adjugate, liftMatrix, matrixWithWork_decode]

def seedOperationWorkBound (t : ℕ) : ℕ :=
  2 * matrixBudget t + (8 * (6 * operationWork t + 2 * t) + 2 * (8 * t))

theorem ordinalMultiplyWithWork_work_le (x y : Ordinal t) :
    (ordinalMultiplyWithWork x y).work ≤ seedOperationWorkBound t := by
  have hp := packMatrix_work_le (product (liftMatrix (matrixWithWork x).value)
    (liftMatrix (matrixWithWork y).value)) (5 * operationWork t) (product_work_le _ _)
  simp only [ordinalMultiplyWithWork, Counted.bind_work, seedOperationWorkBound]
  rw [show 2 * matrixBudget t = matrixBudget t + matrixBudget t by ring,
    show 6 * operationWork t = 5 * operationWork t + operationWork t by ring, Nat.add_assoc]
  exact Nat.add_le_add (matrixWithWork_work_le x) (Nat.add_le_add (matrixWithWork_work_le y) hp)

theorem ordinalInvertWithWork_work_le (x : Ordinal t) :
    (ordinalInvertWithWork x).work ≤ seedOperationWorkBound t := by
  have hp := packMatrix_work_le (adjugate (liftMatrix (matrixWithWork x).value))
    (5 * operationWork t) (adjugate_work_le _)
  simp only [ordinalInvertWithWork, Counted.bind_work, seedOperationWorkBound]
  rw [show 6 * operationWork t = 5 * operationWork t + operationWork t by ring]
  exact Nat.add_le_add ((matrixWithWork_work_le x).trans (Nat.le_mul_of_pos_left _ (by decide))) hp

theorem seedOperationWorkBound_polynomial (t : ℕ) :
    seedOperationWorkBound t ≤ 6750 * (2 ^ (8 * t)) ^ 3 := by
  let h := 2 ^ (8 * t)
  have hp : 0 < h := Nat.pow_pos (by decide)
  have ht : t + 1 ≤ h := by
    have ht' : 8 * t < h := Nat.lt_two_pow_self
    omega
  have hWidth : t + 2 ≤ 2 * h := by omega
  have h₂ : h ^ 2 ≤ h ^ 3 := Nat.pow_le_pow_right hp (by decide)
  have h₁ : h ≤ h ^ 3 := by
    have hh := Nat.pow_le_pow_right hp (show 1 ≤ 3 by decide)
    simpa only [pow_one] using hh
  have hB : operationWork t ≤ 68 * h ^ 2 := calc
    _ ≤ 17 * (2 * h) ^ 2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hWidth 2)
    _ = _ := by ring
  have hCorr : 19 + 6 * (t + 1) ≤ 25 * h := by omega
  have hMatrix : matrixBudget t ≤ 1727 * h ^ 3 := calc
    _ ≤ 27 * h ^ 3 + (25 * h) * (68 * h ^ 2) :=
      Nat.add_le_add (Nat.mul_le_mul_left 27 (ht.trans h₁)) (Nat.mul_le_mul hCorr hB)
    _ = _ := by ring
  have ht₀ : t ≤ h ^ 3 := (Nat.le_succ t).trans (ht.trans h₁)
  unfold seedOperationWorkBound
  calc
    _ ≤ 2 * (1727 * h ^ 3) + (8 * (6 * (68 * h ^ 3) + 2 * h ^ 3) + 2 * (8 * h ^ 3)) :=
      Nat.add_le_add (Nat.mul_le_mul_left 2 hMatrix)
        (Nat.add_le_add (Nat.mul_le_mul_left 8 (Nat.add_le_add
          (Nat.mul_le_mul_left 6 (hB.trans (Nat.mul_le_mul_left 68 h₂))) (Nat.mul_le_mul_left 2 ht₀)))
          (Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left 8 ht₀)))
    _ = _ := by ring

end QLDPCEncoding.CongruenceSeed.SLThreeAddress
