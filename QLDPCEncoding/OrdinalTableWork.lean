import QLDPCEncoding.IndexedOrdinalWork
import Mathlib.Tactic.Ring

/-!
# Counted finite table construction

Lists use the measured binary cursor. Vector construction then fills an
array reserved at the final length, charging for its writes and positions.
-/

namespace QLDPCEncoding.BinaryWordWork

theorem ordinalWidth_le_size (size : ℕ) : (ordinalWidthWithWork size).value ≤ size := by
  rw [ordinalWidthWithWork_value]
  exact Nat.clog_le_of_le_pow Nat.lt_two_pow_self

theorem ordinalWidthWithWork_mono : Monotone fun size => (ordinalWidthWithWork size).value := by
  intro m n h
  change (ordinalWidthWithWork m).value ≤ (ordinalWidthWithWork n).value
  rw [ordinalWidthWithWork_value, ordinalWidthWithWork_value]
  exact Nat.clog_mono_right 2 (Nat.add_le_add_right h 1)

theorem ordinalWidthWithWork_le_scaledPow {n a w : ℕ} (hn : n ≤ a * 2 ^ w) :
    (ordinalWidthWithWork n).value + 1 ≤ (a + 1) * (w + 1) := by
  have hcap : n < 2 ^ (a + w) := calc
    _ ≤ a * 2 ^ w := hn
    _ < 2 ^ a * 2 ^ w := Nat.mul_lt_mul_of_pos_right Nat.lt_two_pow_self (Nat.pow_pos (by decide))
    _ = _ := (pow_add 2 a w).symm
  have hwidth : (ordinalWidthWithWork n).value ≤ a + w := by
    rw [ordinalWidthWithWork_value]
    exact Nat.clog_le_of_le_pow hcap
  calc
    _ ≤ a + w + 1 := Nat.add_le_add_right hwidth _
    _ = a + (w + 1) := Nat.add_assoc ..
    _ ≤ a * (w + 1) + (w + 1) := Nat.add_le_add_right
      (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)) _
    _ = _ := by rw [Nat.add_mul, Nat.one_mul]

theorem ordinalReadWork_width_le (size : ℕ) :
    ordinalReadWork 0 size ≤ 1600 * ((ordinalWidthWithWork size).value + 1) ^ 2 := by
  simp only [ordinalReadWork, Nat.mul_zero, Nat.add_zero, ordinalWidthWithWork_value, Nat.le_refl]

theorem ordinalReadWork_size_le (size : ℕ) : ordinalReadWork 0 size ≤ 1600 * (size + 1) ^ 2 := by
  exact (ordinalReadWork_width_le size).trans (Nat.mul_le_mul_left _
    (Nat.pow_le_pow_left (Nat.add_le_add_right (ordinalWidth_le_size size) 1) 2))

private theorem copyBound_toNat {size x : ℕ} (hx : x ≤ size) :
    (copyWordWithWork (ordinalWidthWithWork size).value x).value.toNat = x := by
  rw [copyWordWithWork_value, BitVec.toNat_ofNat, ordinalWidthWithWork_value]
  exact Nat.mod_eq_of_lt ((Nat.lt_succ_of_le hx).trans_le (Nat.le_pow_clog (by decide) _))

/-- A copied finite index keeps its value at the measured size width. -/
theorem copyFinite_toNat {size : ℕ} (i : Fin size) :
    (copyWordWithWork (ordinalWidthWithWork size).value i.val).value.toNat = i.val :=
  copyBound_toNat i.isLt.le

private theorem splitSum_less_value {m n : ℕ} (i : Fin (m + n)) :
    let w := (ordinalWidthWithWork (m + n)).value
    (lessWithWork (copyWordWithWork w i.val).value (copyWordWithWork w m).value).value =
      decide (i.val < m) := by
  dsimp only
  rw [lessWithWork_value_toNat, copyFinite_toNat, copyBound_toNat (Nat.le_add_right m n)]

private theorem splitSum_offset_value {m n : ℕ} (i : Fin (m + n)) (hi : m ≤ i.val) :
    let w := (ordinalWidthWithWork (m + n)).value
    (addSub true (copyWordWithWork w i.val).value (copyWordWithWork w m).value).value.toNat = i.val - m := by
  let w := (ordinalWidthWithWork (m + n)).value
  have hl := copyFinite_toNat i
  have hr := copyBound_toNat (Nat.le_add_right m n)
  have hle : (copyWordWithWork w m).value ≤ (copyWordWithWork w i.val).value := by
    rwa [BitVec.le_def, hl, hr]
  change (addSub true (copyWordWithWork w i.val).value (copyWordWithWork w m).value).value.toNat = _
  rw [addSub_value, if_pos (show true = true from rfl), BitVec.toNat_sub_of_le hle, hl, hr]

/-- Locate an ordinal in two blocks using their stored total cardinality. -/
def splitSumUsingSizeWithWork {m n : ℕ} (size : ℕ) (hsize : size = m + n)
    (i : Fin (m + n)) : Counted (Fin m ⊕ Fin n) :=
  let width := ordinalWidthWithWork size
  let left := copyWordWithWork width.value i.val
  let boundary := copyWordWithWork width.value m
  let test := lessWithWork left.value boundary.value
  let control := width.work + left.work + boundary.work + test.work + 4
  have htest : test.value = decide (i.val < m) := by
    dsimp only [test, left, boundary, width]
    rw [hsize]
    exact splitSum_less_value i
  if h : test.value then
    ⟨.inl ⟨i.val, by simpa only [htest, decide_eq_true_eq] using h⟩, control⟩
  else
    let offset := addSub true left.value boundary.value
    have hi : m ≤ i.val := Nat.le_of_not_gt (by
      simpa only [htest, decide_eq_true_eq] using h)
    ⟨.inr ⟨offset.value.toNat, by
      have hoff : offset.value.toNat = i.val - m := by
        dsimp only [offset, left, boundary, width]
        rw [hsize]
        exact splitSum_offset_value i hi
      rw [hoff]
      have hb := i.isLt
      omega⟩, control + offset.work⟩

/-- Locate an ordinal in two consecutive blocks using a binary comparison and offset. -/
def splitSumWithWork {m n : ℕ} (i : Fin (m + n)) : Counted (Fin m ⊕ Fin n) :=
  splitSumUsingSizeWithWork (m + n) rfl i

theorem splitSumUsingSizeWithWork_eq {m n : ℕ} (size : ℕ) (hsize : size = m + n) (i : Fin (m + n)) :
    splitSumUsingSizeWithWork size hsize i = splitSumWithWork i := by
  subst size
  rfl

theorem splitSumWithWork_value {m n : ℕ} (i : Fin (m + n)) :
    (splitSumWithWork i).value = finSumFinEquiv.symm i := by
  apply finSumFinEquiv.injective
  rw [Equiv.apply_symm_apply]
  simp only [splitSumWithWork, splitSumUsingSizeWithWork, splitSum_less_value, decide_eq_true_eq]
  split
  · rfl
  · rename_i hi
    apply Fin.ext
    change m + (addSub true (copyWordWithWork _ i.val).value (copyWordWithWork _ m).value).value.toNat = i.val
    rw [splitSum_offset_value i (Nat.le_of_not_gt hi)]
    omega

theorem splitSumWithWork_work_le_width {m n : ℕ} (i : Fin (m + n)) :
    (splitSumWithWork i).work ≤ 60 * ((ordinalWidthWithWork (m + n)).value + 1) ^ 2 := by
  let width := ordinalWidthWithWork (m + n)
  let w := width.value
  have hWidth : width.work ≤ 16 * (w + 1) ^ 2 := ordinalWidthWithWork_work_le _
  have hBound : 16 * (w + 1) ^ 2 + 28 * w + 5 ≤ 60 * (w + 1) ^ 2 := by nlinarith
  refine le_trans ?_ hBound
  simp only [splitSumWithWork, splitSumUsingSizeWithWork, copyWordWithWork_work, lessWithWork_work, addSub_work]
  split
  · change width.work + 2 * w + 2 * w + (12 * w + 1) + 4 ≤ 16 * (w + 1) ^ 2 + 28 * w + 5
    omega
  · change width.work + 2 * w + 2 * w + (12 * w + 1) + 4 + 12 * w ≤ 16 * (w + 1) ^ 2 + 28 * w + 5
    omega

theorem splitSumWithWork_work_le {m n : ℕ} (i : Fin (m + n)) :
    (splitSumWithWork i).work ≤ 60 * (m + n + 1) ^ 2 :=
  (splitSumWithWork_work_le_width i).trans (Nat.mul_le_mul_left _
    (Nat.pow_le_pow_left (Nat.add_le_add_right (ordinalWidth_le_size (m + n)) 1) 2))

private theorem sumOffset_toNat (m : ℕ) {n : ℕ} (i : Fin n) :
    let w := (ordinalWidthWithWork (m + n)).value
    (addSub false (copyWordWithWork w m).value (copyWordWithWork w i.val).value).value.toNat = m + i.val := by
  let w := (ordinalWidthWithWork (m + n)).value
  have hl : (copyWordWithWork w m).value.toNat = m := copyBound_toNat (Nat.le_add_right m n)
  have hr : (copyWordWithWork w i.val).value.toNat = i.val :=
    copyBound_toNat (i.isLt.le.trans (Nat.le_add_left n m))
  have hsum : (copyWordWithWork w m).value.toNat + (copyWordWithWork w i.val).value.toNat < 2 ^ w := by
    rw [hl, hr, show w = Nat.clog 2 (m + n + 1) from ordinalWidthWithWork_value _]
    exact (Nat.add_lt_add_left i.isLt m).trans_le
      ((Nat.le_succ _).trans (Nat.le_pow_clog (by decide) _))
  change (addSub false (copyWordWithWork w m).value (copyWordWithWork w i.val).value).value.toNat = _
  rw [addSub_value, if_neg (by decide : ¬ false = true), BitVec.toNat_add_of_lt hsum, hl, hr]

/-- Join positions in two blocks using their stored total cardinality. -/
def joinSumUsingSizeWithWork {m n : ℕ} (size : ℕ) (hsize : size = m + n) :
    Fin m ⊕ Fin n → Counted (Fin (m + n))
  | .inl i => ⟨i.castAdd n, 4⟩
  | .inr i =>
    let width := ordinalWidthWithWork size
    let boundary := copyWordWithWork width.value m
    let index := copyWordWithWork width.value i.val
    let sum := addSub false boundary.value index.value
    ⟨⟨sum.value.toNat, by
      have hoff : sum.value.toNat = m + i.val := by
        dsimp only [sum, boundary, index, width]
        rw [hsize]
        exact sumOffset_toNat m i
      exact hoff.trans_lt (Nat.add_lt_add_left i.isLt m)⟩,
      width.work + boundary.work + index.work + sum.work + 4⟩

/-- Put the second block after the first by adding its binary offset. -/
def joinSumWithWork {m n : ℕ} (p : Fin m ⊕ Fin n) : Counted (Fin (m + n)) :=
  joinSumUsingSizeWithWork (m + n) rfl p

theorem joinSumUsingSizeWithWork_eq {m n : ℕ} (size : ℕ) (hsize : size = m + n) (p : Fin m ⊕ Fin n) :
    joinSumUsingSizeWithWork size hsize p = joinSumWithWork p := by
  subst size
  rfl

theorem joinSumWithWork_value {m n : ℕ} (p : Fin m ⊕ Fin n) :
    (joinSumWithWork p).value = finSumFinEquiv p := by
  cases p with
  | inl i => rfl
  | inr i => exact Fin.ext (sumOffset_toNat m i)

theorem joinSumWithWork_work_le_width {m n : ℕ} (p : Fin m ⊕ Fin n) :
    (joinSumWithWork p).work ≤ 60 * ((ordinalWidthWithWork (m + n)).value + 1) ^ 2 := by
  let width := ordinalWidthWithWork (m + n)
  let w := width.value
  have hw : width.work ≤ 16 * (w + 1) ^ 2 := ordinalWidthWithWork_work_le _
  cases p with
  | inl i =>
    change 4 ≤ 60 * (w + 1) ^ 2
    exact (by decide : 4 ≤ 60).trans (Nat.le_mul_of_pos_right _ (Nat.pow_pos (Nat.succ_pos _)))
  | inr i =>
    simp only [joinSumWithWork, joinSumUsingSizeWithWork, copyWordWithWork_work, addSub_work]
    change width.work + 2 * w + 2 * w + 12 * w + 4 ≤ 60 * (w + 1) ^ 2
    nlinarith

/-- Split a row-major ordinal using the measured index decoder. -/
abbrev splitMeasuredWithWork {m n : ℕ} (i : Fin (m * n)) : Counted (Fin m × Fin n) :=
  splitProductOrdinalWithWork i

theorem splitMeasuredWithWork_value {m n : ℕ} (i : Fin (m * n)) :
    (splitMeasuredWithWork i).value = finProdFinEquiv.symm i :=
  splitProductOrdinalWithWork_value i

theorem splitMeasuredWithWork_work_le_width {m n : ℕ} (i : Fin (m * n)) :
    (splitMeasuredWithWork i).work ≤ 60 * ((ordinalWidthWithWork (m * n)).value + 1) ^ 2 := by
  simpa only [indexWorkBound, ordinalWidthWithWork_value] using splitProductOrdinalWithWork_index_bound i

theorem splitMeasuredWithWork_work_le {m n : ℕ} (i : Fin (m * n)) :
    (splitMeasuredWithWork i).work ≤ 60 * (m * n + 1) ^ 2 :=
  (splitMeasuredWithWork_work_le_width i).trans (Nat.mul_le_mul_left _
    (Nat.pow_le_pow_left (Nat.add_le_add_right (ordinalWidth_le_size (m * n)) 1) 2))

theorem splitMeasuredWithWork_work_le_of_fits {m n w : ℕ} (i : Fin (m * n)) (h : m * n < 2 ^ w) :
    (splitMeasuredWithWork i).work ≤ 60 * (w + 1) ^ 2 :=
  splitProductOrdinalWithWork_work_le i h

private theorem joinOrdinal_lt {m n : ℕ} (i : Fin m) (j : Fin n) : i.val * n + j.val < m * n := calc
  _ < i.val * n + n := Nat.add_lt_add_left j.isLt _
  _ = (i.val + 1) * n := by rw [Nat.add_mul, Nat.one_mul]
  _ ≤ _ := Nat.mul_le_mul_right n i.isLt

private theorem joinWord_toNat {w x n y : ℕ} (lhs stride rhs : BitVec w)
    (hl : lhs.toNat = x) (hn : stride.toNat = n) (hr : rhs.toNat = y) (h : x * n + y < 2 ^ w) :
    (addSub false (multiply lhs stride).value rhs).value.toNat = x * n + y := by
  have hm : (multiply lhs stride).value.toNat = x * n := by
    rw [multiply_value, BitVec.toNat_mul, hl, hn, Nat.mod_eq_of_lt ((Nat.le_add_right _ _).trans_lt h)]
  have hsum : (multiply lhs stride).value.toNat + rhs.toNat < 2 ^ w := by rwa [hm, hr]
  simp only [addSub_value, Bool.false_eq_true, if_false, BitVec.toNat_add_of_lt hsum, hm, hr]

private theorem joinCopiedWords_toNat {m n : ℕ} (i : Fin m) (j : Fin n) :
    let w := (ordinalWidthWithWork (m * n)).value
    (addSub false (multiply (copyWordWithWork w i.val).value (copyWordWithWork w n).value).value
      (copyWordWithWork w j.val).value).value.toNat = i.val * n + j.val := by
  let w := (ordinalWidthWithWork (m * n)).value
  have hw : m * n < 2 ^ w := by
    rw [show w = Nat.clog 2 (m * n + 1) from ordinalWidthWithWork_value _]
    exact Nat.le_pow_clog (by decide) _
  have hm : m ≤ m * n := Nat.le_mul_of_pos_right _ ((Nat.zero_le _).trans_lt j.isLt)
  have hn : n ≤ m * n := Nat.le_mul_of_pos_left _ ((Nat.zero_le _).trans_lt i.isLt)
  have hRead (x : ℕ) (hx : x < 2 ^ w) : (copyWordWithWork w x).value.toNat = x := by
    simp only [copyWordWithWork_value, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hx]
  exact joinWord_toNat _ _ _ (hRead _ ((i.isLt.trans_le hm).trans hw)) (hRead _ (hn.trans_lt hw))
    (hRead _ ((j.isLt.trans_le hn).trans hw)) ((joinOrdinal_lt i j).trans hw)

/-- Join an indexed pair using a previously computed product cardinality. -/
def joinMeasuredUsingSizeWithWork {m n : ℕ} (size : ℕ) (hsize : size = m * n)
    (i : Fin m) (j : Fin n) : Counted (Fin (m * n)) :=
  let width := ordinalWidthWithWork size
  let left := copyWordWithWork width.value i.val
  let stride := copyWordWithWork width.value n
  let right := copyWordWithWork width.value j.val
  let product := multiply left.value stride.value
  let result := addSub false product.value right.value
  ⟨⟨result.value.toNat, by
    change (addSub false (multiply (copyWordWithWork width.value i.val).value
      (copyWordWithWork width.value n).value).value (copyWordWithWork width.value j.val).value).value.toNat < m * n
    dsimp only [width]
    rw [hsize, joinCopiedWords_toNat i j]
    exact joinOrdinal_lt i j⟩,
    width.work + left.work + stride.work + right.work + product.work + result.work⟩

/-- Join an indexed pair using copied words, binary multiplication, and binary addition. -/
def joinMeasuredWithWork {m n : ℕ} (i : Fin m) (j : Fin n) : Counted (Fin (m * n)) :=
  joinMeasuredUsingSizeWithWork (m * n) rfl i j

theorem joinMeasuredUsingSizeWithWork_eq {m n : ℕ} (size : ℕ) (hsize : size = m * n)
    (i : Fin m) (j : Fin n) :
    joinMeasuredUsingSizeWithWork size hsize i j = joinMeasuredWithWork i j := by
  subst size
  rfl

theorem joinMeasuredWithWork_value {m n : ℕ} (i : Fin m) (j : Fin n) :
    (joinMeasuredWithWork i j).value = finProdFinEquiv (i, j) := by
  apply Fin.ext
  exact (joinCopiedWords_toNat i j).trans (by change i.val * n + j.val = j.val + n * i.val; ac_rfl)

theorem joinMeasuredWithWork_work_le_width {m n : ℕ} (i : Fin m) (j : Fin n) :
    (joinMeasuredWithWork i j).work ≤ 60 * ((ordinalWidthWithWork (m * n)).value + 1) ^ 2 := by
  let width := ordinalWidthWithWork (m * n)
  let w := width.value
  have hWidth : width.work ≤ 16 * (w + 1) ^ 2 := ordinalWidthWithWork_work_le _
  have hMul : (multiply (copyWordWithWork w i.val).value (copyWordWithWork w n).value).work ≤ 17 * (w + 1) ^ 2 :=
    multiply_work_le _ _
  simp only [joinMeasuredWithWork, joinMeasuredUsingSizeWithWork, copyWordWithWork_work, addSub_work]
  change width.work + 2 * w + 2 * w + 2 * w +
    (multiply (copyWordWithWork w i.val).value (copyWordWithWork w n).value).work + 12 * w ≤ _
  nlinarith

theorem joinMeasuredWithWork_work_le {m n : ℕ} (i : Fin m) (j : Fin n) :
    (joinMeasuredWithWork i j).work ≤ 60 * (m * n + 1) ^ 2 :=
  (joinMeasuredWithWork_work_le_width i j).trans (Nat.mul_le_mul_left _
    (Nat.pow_le_pow_left (Nat.add_le_add_right (ordinalWidth_le_size (m * n)) 1) 2))

end QLDPCEncoding.BinaryWordWork

namespace QLDPCEncoding.IndexedEntries

open BinaryWordWork

universe u

variable {A : Type u} {n : ℕ}

/-- Pack a finite position and read the list using the packed decrement scan. -/
def readFiniteListWithWork (xs : List A) (i : Fin n) : Counted (Option A) :=
  let width := ordinalWidthWithWork n
  let position := copyWordWithWork width.value i.val
  let result := readListPacked xs position.value
  ⟨result.value, width.work + position.work + result.work⟩

theorem readFiniteListWithWork_value (xs : List A) (i : Fin n) :
    (readFiniteListWithWork xs i).value = xs[i.val]? := by
  simp only [readFiniteListWithWork, readListPacked_value, copyFinite_toNat]

theorem readFiniteListWithWork_work_le_width (xs : List A) (i : Fin n) :
    let w := (ordinalWidthWithWork n).value
    (readFiniteListWithWork xs i).work ≤ 16 * (w + 1) ^ 2 + 2 * w + (24 * w + 4) * (xs.length + 1) := by
  simp only [readFiniteListWithWork, copyWordWithWork_work]
  exact Nat.add_le_add (Nat.add_le_add_right (ordinalWidthWithWork_work_le n) _)
    (readListPacked_work_le ..)

theorem readFiniteListWithWork_work_le (xs : List A) (i : Fin n) (hlen : xs.length = n) :
    (readFiniteListWithWork xs i).work ≤ 50 * (n + 1) ^ 2 := by
  let width := ordinalWidthWithWork n
  let w := width.value
  have hw : w ≤ n := ordinalWidth_le_size n
  have hm : width.work ≤ 16 * (n + 1) ^ 2 := (ordinalWidthWithWork_work_le n).trans
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.add_le_add_right hw 1) 2))
  have hr : (readListPacked xs (copyWordWithWork w i.val).value).work ≤ (24 * n + 4) * (n + 1) := by
    exact (readListPacked_work_le ..).trans (Nat.mul_le_mul
      (Nat.add_le_add_right (Nat.mul_le_mul_left _ hw) _) (Nat.add_le_add_right hlen.le 1))
  simp only [readFiniteListWithWork, copyWordWithWork_work]
  change width.work + 2 * w + (readListPacked xs (copyWordWithWork w i.val).value).work ≤ _
  exact (Nat.add_le_add (Nat.add_le_add hm (Nat.mul_le_mul_left _ hw)) hr).trans (by nlinarith)

end QLDPCEncoding.IndexedEntries

namespace QLDPCEncoding.Counted

open BinaryWordWork

universe u

variable {A : Type u} {n : ℕ}

/-- Enumerate a bounded integer interval with the measured binary cursor. -/
def listOfFnWithWork (f : Fin n → Counted A) : Counted (List A) :=
  (⟨n, f⟩ : IndexedEntries A).listWithWork

/-- Enumerate using a previously computed cardinality. -/
def listOfFnUsingSizeWithWork (size : ℕ) (hsize : size = n) (f : Fin n → Counted A) : Counted (List A) :=
  listOfFnWithWork (fun i : Fin size => f (i.cast hsize))

theorem listOfFnUsingSizeWithWork_eq (size : ℕ) (hsize : size = n) (f : Fin n → Counted A) :
    listOfFnUsingSizeWithWork size hsize f = listOfFnWithWork f := by
  subst size
  rfl

@[simp] theorem listOfFnWithWork_value (f : Fin n → Counted A) :
    (listOfFnWithWork f).value = List.ofFn (fun i => (f i).value) :=
  IndexedEntries.listWithWork_value ⟨n, f⟩

/-- A common control budget for a table of at most `n` entries. -/
def tableControlWork (n : ℕ) : ℕ := 2000 * (n + 1) ^ 2

theorem listOfFnWithWork_work_le_sum (f : Fin n → Counted A) :
    (listOfFnWithWork f).work ≤ (∑ i, (f i).work) + (n + 1) * ordinalReadWork 0 n := by
  rw [Nat.succ_mul]
  exact IndexedEntries.listWithWork_work_le_sum (⟨n, f⟩ : IndexedEntries A)

theorem listOfFnWithWork_work_le_read (f : Fin n → Counted A) (K : ℕ) (h : ∀ i, (f i).work ≤ K) :
    (listOfFnWithWork f).work ≤ (n + 1) * (K + ordinalReadWork 0 n) := by
  have he := IndexedEntries.listWithWork_work_le (⟨n, f⟩ : IndexedEntries A) K h
  rw [IndexedEntries.values_length] at he
  calc
    _ ≤ n * (K + ordinalReadWork 0 n) + ordinalReadWork 0 n := he
    _ ≤ n * (K + ordinalReadWork 0 n) + (K + ordinalReadWork 0 n) :=
      Nat.add_le_add_left (Nat.le_add_left ..) _
    _ = _ := by rw [Nat.succ_mul]

theorem listOfFnWithWork_work_le (f : Fin n → Counted A) (K : ℕ) (h : ∀ i, (f i).work ≤ K) :
    (listOfFnWithWork f).work ≤ (n + 1) * (K + tableControlWork n) :=
  (listOfFnWithWork_work_le_read f K h).trans (Nat.mul_le_mul_left _ (Nat.add_le_add_left
    ((ordinalReadWork_size_le n).trans (Nat.mul_le_mul_right _ (by decide))) _))

private def pushArray (cost : ℕ) (acc : Counted (Array A)) (entry : A) : Counted (Array A) :=
  ⟨acc.value.push entry, acc.work + cost⟩

private def fillArray (capacity cost : ℕ) (entries : List A) : Counted (Array A) :=
  entries.foldl (pushArray cost) ⟨Array.emptyWithCapacity capacity, capacity + 1⟩

private theorem foldArray_toList (entries : List A) (acc : Counted (Array A)) (cost : ℕ) :
    (entries.foldl (pushArray cost) acc).value.toList = acc.value.toList ++ entries := by
  induction entries generalizing acc with
  | nil => simp
  | cons x xs ih => simp only [List.foldl_cons, ih, pushArray, Array.toList_push, List.append_assoc, List.singleton_append]

private theorem fillArray_toList (capacity cost : ℕ) (entries : List A) :
    (fillArray capacity cost entries).value.toList = entries := by
  simp [fillArray, foldArray_toList]

private theorem foldArray_work (entries : List A) (acc : Counted (Array A)) (cost : ℕ) :
    (entries.foldl (pushArray cost) acc).work = acc.work + entries.length * cost := by
  induction entries generalizing acc with
  | nil => simp
  | cons x xs ih => simp only [List.foldl_cons, ih, pushArray, List.length_cons, Nat.succ_mul]; omega

private theorem fillArray_work (capacity cost : ℕ) (entries : List A) :
    (fillArray capacity cost entries).work = capacity + 1 + entries.length * cost :=
  foldArray_work _ _ _

/-- Execute the measured enumeration and fill a vector at its known capacity. -/
def vectorOfFnWithWork (f : Fin n → Counted A) : Counted (Vector A n) :=
  let entries := listOfFnWithWork f
  let width := ordinalWidthWithWork n
  let out := fillArray n (8 * (width.value + 1)) entries.value
  ⟨⟨out.value, by
    rw [← Array.length_toList, show out.value.toList = entries.value from fillArray_toList ..]
    simp only [entries, listOfFnWithWork_value, List.length_ofFn]⟩,
    entries.work + width.work + out.work⟩

/-- Fill a vector using a previously computed cardinality. -/
def vectorOfFnUsingSizeWithWork (size : ℕ) (hsize : size = n) (f : Fin n → Counted A) :
    Counted (Vector A n) :=
  cast (congrArg (Vector A) hsize) <$> vectorOfFnWithWork (fun i : Fin size => f (i.cast hsize))

theorem vectorOfFnUsingSizeWithWork_eq (size : ℕ) (hsize : size = n) (f : Fin n → Counted A) :
    vectorOfFnUsingSizeWithWork size hsize f = vectorOfFnWithWork f := by
  subst size
  rfl

@[simp] theorem vectorOfFnWithWork_value (f : Fin n → Counted A) :
    (vectorOfFnWithWork f).value = Vector.ofFn (fun i => (f i).value) := by
  apply Vector.toList_inj.mp
  rw [Vector.toList_ofFn]
  change (fillArray n (8 * ((ordinalWidthWithWork n).value + 1)) (listOfFnWithWork f).value).value.toList = _
  rw [fillArray_toList, listOfFnWithWork_value]

/-- Cursor and array writes, expressed using the binary width of the positions. -/
def vectorControlWork (n : ℕ) : ℕ :=
  (n + 1) * (1625 * ((ordinalWidthWithWork n).value + 1) ^ 2)

theorem vectorOfFnWithWork_work_le_width_sum (f : Fin n → Counted A) :
    (vectorOfFnWithWork f).work ≤ (∑ i, (f i).work) + vectorControlWork n := by
  let w := (ordinalWidthWithWork n).value
  let B := (w + 1) ^ 2
  have hp : 0 < B := Nat.pow_pos (Nat.succ_pos _)
  have hw : w + 1 ≤ B := Nat.le_self_pow (by decide) _
  have he : (listOfFnWithWork f).work ≤ (∑ i, (f i).work) + (n + 1) * (1600 * B) :=
    (listOfFnWithWork_work_le_sum f).trans (Nat.add_le_add_left
      (Nat.mul_le_mul_left _ (ordinalReadWork_width_le n)) _)
  have hm : (ordinalWidthWithWork n).work ≤ (n + 1) * (16 * B) :=
    (ordinalWidthWithWork_work_le n).trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))
  have ha : n + 1 + n * (8 * (w + 1)) ≤ (n + 1) * (9 * B) := calc
    _ ≤ (n + 1) * B + (n + 1) * (8 * B) := Nat.add_le_add (Nat.le_mul_of_pos_right _ hp)
      (Nat.mul_le_mul (Nat.le_succ _) (Nat.mul_le_mul_left _ hw))
    _ = _ := by ring
  simp only [vectorOfFnWithWork, fillArray_work, listOfFnWithWork_value, List.length_ofFn]
  change (listOfFnWithWork f).work + (ordinalWidthWithWork n).work + (n + 1 + n * (8 * (w + 1))) ≤ _
  calc
    _ ≤ ((∑ i, (f i).work) + (n + 1) * (1600 * B)) + (n + 1) * (16 * B) + (n + 1) * (9 * B) :=
      Nat.add_le_add (Nat.add_le_add he hm) ha
    _ = _ := by change _ = (∑ i, (f i).work) + (n + 1) * (1625 * B); ring

theorem vectorOfFnWithWork_work_le_sum (f : Fin n → Counted A) :
    (vectorOfFnWithWork f).work ≤ (∑ i, (f i).work) + (n + 1) * tableControlWork n :=
  (vectorOfFnWithWork_work_le_width_sum f).trans (Nat.add_le_add_left (Nat.mul_le_mul_left _
    (Nat.mul_le_mul (by decide : 1625 ≤ 2000) (Nat.pow_le_pow_left
      (Nat.add_le_add_right (ordinalWidth_le_size n) 1) 2))) _)

theorem vectorOfFnWithWork_work_le (f : Fin n → Counted A) (K : ℕ) (h : ∀ i, (f i).work ≤ K) :
    (vectorOfFnWithWork f).work ≤ (n + 1) * (K + tableControlWork n) := by
  have hs : (∑ i, (f i).work) ≤ n * K := by
    simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, Nat.nsmul_eq_mul] using
      (Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => h i)
  calc
    _ ≤ (∑ i, (f i).work) + (n + 1) * tableControlWork n := vectorOfFnWithWork_work_le_sum f
    _ ≤ (n + 1) * K + (n + 1) * tableControlWork n :=
      Nat.add_le_add_right (hs.trans (Nat.mul_le_mul_right _ (Nat.le_succ _))) _
    _ = _ := (Nat.mul_add ..).symm

/-- Construct and store the entries in the supplied finite order. -/
def cacheOfFnWithWork {P : Type u} (order : Fin n ≃ P) (op : P → Counted A) : Counted (P → A) :=
  (fun entries : Vector A n => fun p => entries[(order.symm p).val]) <$>
    vectorOfFnWithWork (op ∘ order)

@[simp] theorem cacheOfFnWithWork_value {P : Type u} (order : Fin n ≃ P) (op : P → Counted A) :
    (cacheOfFnWithWork order op).value = fun p => (op p).value := by
  funext p
  simp only [cacheOfFnWithWork, Counted.map_value, vectorOfFnWithWork_value, Vector.getElem_ofFn,
    Function.comp_apply]
  exact congrArg (fun q => (op q).value) (order.apply_symm_apply p)

theorem cacheOfFnWithWork_work_le {P : Type u} (order : Fin n ≃ P) (op : P → Counted A) (K : ℕ)
    (h : ∀ p, (op p).work ≤ K) :
    (cacheOfFnWithWork order op).work ≤ (n + 1) * (K + tableControlWork n) :=
  vectorOfFnWithWork_work_le _ _ (fun i => h (order i))

private def packBitsWithWork : List Bool → Counted (Σ w : ℕ, BitVec w)
  | [] => ⟨⟨0, 0⟩, 1⟩
  | b :: bs =>
    let tail := packBitsWithWork bs
    ⟨⟨tail.value.1 + 1, BitVec.concat tail.value.2 b⟩,
      tail.work + 12 * (tail.value.1 + 1) + 4⟩

private theorem packBitsWithWork_value (bs : List Bool) :
    (packBitsWithWork bs).value = ⟨bs.length, BitVec.ofBoolListLE bs⟩ := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    exact congrArg (fun p : Σ w : ℕ, BitVec w => (⟨p.1 + 1, p.2.concat b⟩ : Σ w : ℕ, BitVec w)) ih

private theorem packBitsWithWork_work_le (bs : List Bool) :
    (packBitsWithWork bs).work ≤ 20 * (bs.length + 1) ^ 2 := by
  induction bs with
  | nil => decide
  | cons b bs ih =>
    simp only [packBitsWithWork, packBitsWithWork_value, List.length_cons]
    nlinarith

/-- Read a word with the measured cursor, then pack the bits from low to high. -/
def bitVecOfFnWithWork (read : Fin n → Counted Bool) : Counted (BitVec n) :=
  let entries := listOfFnWithWork read
  let packed := packBitsWithWork entries.value
  have hw : packed.value.1 = n := by
    simp only [packed, packBitsWithWork_value, entries, listOfFnWithWork_value, List.length_ofFn]
  ⟨packed.value.2.cast hw, entries.work + packed.work⟩

theorem bitVecOfFnWithWork_getLsbD (read : Fin n → Counted Bool) (i : Fin n) :
    (bitVecOfFnWithWork read).value.getLsbD i.val = (read i).value := by
  let bs := (listOfFnWithWork read).value
  have hlen : bs.length = n := by simp [bs]
  have hi : i.val < bs.length := hlen.symm ▸ i.isLt
  have hw : (packBitsWithWork bs).value.1 = n :=
    (congrArg Sigma.fst (packBitsWithWork_value bs)).trans hlen
  change ((packBitsWithWork bs).value.2.cast hw).getLsbD i.val = _
  have hbit := congrArg (fun p : Σ w : ℕ, BitVec w => p.2.getLsbD i.val) (packBitsWithWork_value bs)
  change (packBitsWithWork bs).value.2.getLsbD i.val = (BitVec.ofBoolListLE bs).getLsbD i.val at hbit
  rw [BitVec.getLsbD_cast, hbit, BitVec.getLsbD_ofBoolListLE,
    List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
  simp [bs]

private theorem packEnumeratedBits_work_le (read : Fin n → Counted Bool) :
    (packBitsWithWork (listOfFnWithWork read).value).work ≤ 20 * (n + 1) ^ 2 := by
  have hp := packBitsWithWork_work_le (listOfFnWithWork read).value
  have hlen : (listOfFnWithWork read).value.length = n := by
    simp only [listOfFnWithWork_value, List.length_ofFn]
  rwa [hlen] at hp

theorem bitVecOfFnWithWork_work_le_sum (read : Fin n → Counted Bool) :
    (bitVecOfFnWithWork read).work ≤ (∑ i, (read i).work) +
      ((n + 1) * tableControlWork n + 20 * (n + 1) ^ 2) := by
  have hcursor : ordinalReadWork 0 n ≤ tableControlWork n :=
    (ordinalReadWork_size_le n).trans (Nat.mul_le_mul_right _ (by decide))
  have hread := (listOfFnWithWork_work_le_sum read).trans
    (Nat.add_le_add_left (Nat.mul_le_mul_left _ hcursor) _)
  exact (Nat.add_le_add hread (packEnumeratedBits_work_le read)).trans_eq (Nat.add_assoc ..)

theorem bitVecOfFnWithWork_work_le (read : Fin n → Counted Bool) (K : ℕ)
    (h : ∀ i, (read i).work ≤ K * (n + 1) ^ 2) :
    (bitVecOfFnWithWork read).work ≤ (K + 2020) * (n + 1) ^ 3 := by
  have hpow : (n + 1) ^ 2 ≤ (n + 1) ^ 3 := Nat.pow_le_pow_right (Nat.succ_pos _) (by decide)
  calc
    _ ≤ (n + 1) * (K * (n + 1) ^ 2 + tableControlWork n) + 20 * (n + 1) ^ 2 :=
      Nat.add_le_add (listOfFnWithWork_work_le read _ h) (packEnumeratedBits_work_le read)
    _ ≤ (n + 1) * (K * (n + 1) ^ 2 + tableControlWork n) + 20 * (n + 1) ^ 3 :=
      Nat.add_le_add_left (Nat.mul_le_mul_left _ hpow) _
    _ = _ := by unfold tableControlWork; ring

end QLDPCEncoding.Counted
