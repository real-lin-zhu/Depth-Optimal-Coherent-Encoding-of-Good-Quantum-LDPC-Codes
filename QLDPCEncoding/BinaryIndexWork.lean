import QLDPCEncoding.BinaryWordWork
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Size
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Binary index comparisons and splits

A comparison uses the carry of a subtraction. Division emits one
quotient bit per round and retains the remainder. A product index can
therefore be split without running a loop proportional to either
factor of the product.
-/

namespace QLDPCEncoding.BinaryWordWork

variable {w : ℕ}

/-- Count the passes over a binary natural needed to obtain its width. -/
def ordinalWidthWithWork (n : ℕ) : Counted ℕ :=
  Nat.binaryRec ⟨0, 1⟩ (fun _ _ tail =>
    let width := tail.value + 1
    ⟨width, tail.work + (8 * width + 4)⟩) n

theorem ordinalWidthWithWork_value (n : ℕ) :
    (ordinalWidthWithWork n).value = Nat.clog 2 (n + 1) := by
  have hsize (x : ℕ) : (ordinalWidthWithWork x).value = x.size := by
    induction x using Nat.binaryRec' with
    | zero => rfl
    | bit b x h ih =>
      simp only [ordinalWidthWithWork, Nat.binaryRec_eq _ _ (.inr h),
        Nat.size_bit (Nat.bit_ne_zero_iff.mpr h)]
      exact congrArg Nat.succ ih
  rw [hsize]
  exact le_antisymm (Nat.size_le.mpr (Nat.le_pow_clog (by decide) _))
    (Nat.clog_le_of_le_pow (Nat.lt_size_self n))

theorem lt_ordinalWidth_pow (n : ℕ) : n < 2 ^ (ordinalWidthWithWork n).value := by
  rw [ordinalWidthWithWork_value]
  exact Nat.le_pow_clog (by decide) _

theorem ordinalWidthWithWork_work_le (n : ℕ) :
    (ordinalWidthWithWork n).work ≤ 16 * ((ordinalWidthWithWork n).value + 1) ^ 2 := by
  induction n using Nat.binaryRec' with
  | zero => decide
  | bit b n h ih =>
    let tail := ordinalWidthWithWork n
    have hw : ordinalWidthWithWork (Nat.bit b n) =
        ⟨tail.value + 1, tail.work + (8 * (tail.value + 1) + 4)⟩ :=
      Nat.binaryRec_eq _ _ (.inr h)
    rw [hw]
    change tail.work + (8 * (tail.value + 1) + 4) ≤ 16 * ((tail.value + 1) + 1) ^ 2
    have htail : tail.work ≤ 16 * (tail.value + 1) ^ 2 := ih
    have hstep : 16 * (tail.value + 1) ^ 2 + (8 * (tail.value + 1) + 4) ≤
        16 * ((tail.value + 1) + 1) ^ 2 := by
      simp only [Nat.pow_two, Nat.mul_add, Nat.add_mul, Nat.mul_one, Nat.one_mul]
      omega
    exact (Nat.add_le_add_right htail _).trans hstep

/-- Copy the low bits of a binary natural into a word of the requested width. -/
def copyWordWithWork (w n : ℕ) : Counted (BitVec w) :=
  tabulate 1 fun i => n.testBit i.val

theorem copyWordWithWork_value (w n : ℕ) :
    (copyWordWithWork w n).value = BitVec.ofNat w n := by
  have h (i : Fin w) : n.testBit i.val = (BitVec.ofNat w n)[i.val] := by
    rw [← BitVec.getLsbD_eq_getElem i.isLt, BitVec.getLsbD_ofNat]
    simp [i.isLt]
  simp only [copyWordWithWork, tabulate_spec 1 _ _ h]

theorem copyWordWithWork_work (w n : ℕ) : (copyWordWithWork w n).work = 2 * w :=
  tabulate_work ..

/-- Multiply two cardinalities in a word wide enough for the full product. -/
def multiplyNatWithWork (x y : ℕ) : Counted ℕ :=
  let wx := ordinalWidthWithWork x
  let wy := ordinalWidthWithWork y
  let width := wx.value + wy.value
  let lhs := copyWordWithWork width x
  let rhs := copyWordWithWork width y
  let product := multiply lhs.value rhs.value
  ⟨product.value.toNat, wx.work + wy.work + lhs.work + rhs.work + product.work + 4 * (width + 1)⟩

theorem multiplyNatWithWork_value (x y : ℕ) : (multiplyNatWithWork x y).value = x * y := by
  let u := (ordinalWidthWithWork x).value
  let v := (ordinalWidthWithWork y).value
  have hx : x < 2 ^ (u + v) := (lt_ordinalWidth_pow _).trans_le
    (Nat.pow_le_pow_right (by decide) (Nat.le_add_right _ _))
  have hy : y < 2 ^ (u + v) := (lt_ordinalWidth_pow _).trans_le
    (Nat.pow_le_pow_right (by decide) (Nat.le_add_left _ _))
  have hp : x * y < 2 ^ (u + v) := calc
    _ ≤ x * 2 ^ v := Nat.mul_le_mul_left _ (lt_ordinalWidth_pow y).le
    _ < 2 ^ u * 2 ^ v := Nat.mul_lt_mul_of_pos_right (lt_ordinalWidth_pow x) (Nat.pow_pos (by decide))
    _ = _ := (Nat.pow_add 2 u v).symm
  change (multiply (copyWordWithWork (u + v) x).value (copyWordWithWork (u + v) y).value).value.toNat = _
  simp only [multiply_value, copyWordWithWork_value, BitVec.toNat_mul, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy, Nat.mod_eq_of_lt hp]

theorem multiplyNatWithWork_work_le_of_fits {x y width : ℕ} (hx : x < 2 ^ width) (hy : y < 2 ^ width) :
    (multiplyNatWithWork x y).work ≤ 120 * (width + 1) ^ 2 := by
  let wx := ordinalWidthWithWork x
  let wy := ordinalWidthWithWork y
  let w := wx.value + wy.value
  let B := width + 1
  have hu : wx.value ≤ width := (ordinalWidthWithWork_value x).trans_le (Nat.clog_le_of_le_pow hx)
  have hv : wy.value ≤ width := (ordinalWidthWithWork_value y).trans_le (Nat.clog_le_of_le_pow hy)
  have hw : w + 1 ≤ 2 * B := by dsimp only [w, B]; omega
  have hleft : wx.work ≤ 16 * B ^ 2 := (ordinalWidthWithWork_work_le x).trans
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.add_le_add_right hu 1) 2))
  have hright : wy.work ≤ 16 * B ^ 2 := (ordinalWidthWithWork_work_le y).trans
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.add_le_add_right hv 1) 2))
  let lhs := copyWordWithWork w x
  let rhs := copyWordWithWork w y
  have hproduct : (multiply lhs.value rhs.value).work ≤ 68 * B ^ 2 := calc
    _ ≤ 17 * (w + 1) ^ 2 := multiply_work_le _ _
    _ ≤ 17 * (2 * B) ^ 2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hw 2)
    _ = _ := by rw [Nat.mul_pow, ← Nat.mul_assoc]
  have hlin : B ≤ B ^ 2 := Nat.le_self_pow (by decide) _
  change wx.work + wy.work + lhs.work + rhs.work + (multiply lhs.value rhs.value).work +
    4 * (w + 1) ≤ 120 * B ^ 2
  rw [show lhs.work = 2 * w from copyWordWithWork_work .., show rhs.work = 2 * w from copyWordWithWork_work ..]
  omega

theorem decrement_toNat (i : BitVec w) (hi : 0 < i.toNat) :
    (addSub true i 1).value.toNat = i.toNat - 1 := by
  have h₁ : (1 : BitVec w).toNat = 1 :=
    Nat.mod_eq_of_lt ((Nat.succ_le_of_lt hi).trans_lt i.isLt)
  have hle : (1 : BitVec w) ≤ i := by
    rw [BitVec.le_def, h₁]
    exact hi
  simp only [addSub_value, if_true, BitVec.toNat_sub_of_le hle, h₁]

private def comparePass (x y : BitVec w) : (Bool × ℕ) × BitVec w :=
  BitVec.iunfoldr (fun i (state : Bool × ℕ) =>
    let c := (BitVec.adcb (x.getLsbD i.val) (!(y.getLsbD i.val)) state.1).1
    ((c, state.2 + 12), false)) (true, 0)

private theorem comparePass_state (x y : BitVec w) :
    (comparePass x y).1 = (BitVec.carry w x (~~~y) true, 12 * w) := by
  apply BitVec.iunfoldr.fst_eq (fun i => (BitVec.carry i x (~~~y) true, 12 * i)) _ (by simp)
  intro i
  simp [BitVec.adcb, BitVec.carry_succ, i.isLt, Nat.mul_succ]

def lessWithWork (x y : BitVec w) : Counted Bool :=
  let state := (comparePass x y).1
  ⟨!state.1, state.2 + 1⟩

theorem lessWithWork_value (x y : BitVec w) : (lessWithWork x y).value = decide (x < y) := by
  unfold lessWithWork
  rw [comparePass_state]
  exact (BitVec.ult_eq_not_carry x y).symm

theorem lessWithWork_work (x y : BitVec w) : (lessWithWork x y).work = 12 * w + 1 := by
  unfold lessWithWork
  rw [comparePass_state]

private def shiftIn (x : BitVec w) (b : Bool) : Counted (BitVec w) :=
  tabulate 1 fun i => if i.val = 0 then b else x.getLsbD (i.val - 1)

private theorem shiftIn_value (x : BitVec w) (b : Bool) : (shiftIn x b).value = x.shiftConcat b := by
  unfold shiftIn
  rw [tabulate_spec 1 _ (x.shiftConcat b)]
  intro i
  rw [← BitVec.getLsbD_eq_getElem i.isLt, BitVec.getLsbD_shiftConcat]
  simp [i.isLt]

private theorem shiftIn_work (x : BitVec w) (b : Bool) : (shiftIn x b).work = 2 * w :=
  tabulate_work ..

private def divideStep (args : BitVec.DivModArgs w) (state : BitVec.DivModState w) :
    Counted (BitVec.DivModState w) := do
  let remaining := state.wn - 1
  let rest ← shiftIn state.r (args.n.getLsbD remaining)
  let smaller ← lessWithWork rest args.d
  let quotient ← shiftIn state.q (!smaller)
  let remainder ← if smaller then pure rest else addSub true rest args.d
  ⟨{ wn := remaining, wr := state.wr + 1, q := quotient, r := remainder }, 7⟩

private theorem divideStep_value (args : BitVec.DivModArgs w) (state : BitVec.DivModState w) :
    (divideStep args state).value = BitVec.divSubtractShift args state := by
  let rest := state.r.shiftConcat (args.n.getLsbD (state.wn - 1))
  by_cases h : rest < args.d
  · simp [divideStep, BitVec.divSubtractShift, shiftIn_value, lessWithWork_value, ← show
      rest = state.r.shiftConcat (args.n.getLsbD (state.wn - 1)) from rfl, h]
  · simp [divideStep, BitVec.divSubtractShift, shiftIn_value, lessWithWork_value, addSub_value, ← show
      rest = state.r.shiftConcat (args.n.getLsbD (state.wn - 1)) from rfl, h]

private theorem divideStep_work_le (args : BitVec.DivModArgs w) (state : BitVec.DivModState w) :
    (divideStep args state).work ≤ 28 * w + 8 := by
  simp only [divideStep, Counted.bind_work, shiftIn_work, lessWithWork_work]
  split <;> simp [Counted.pure_work, addSub_work] <;> omega

private def divideLoop (args : BitVec.DivModArgs w) :
    ℕ → BitVec.DivModState w → Counted (BitVec.DivModState w)
  | 0, state => pure state
  | rounds + 1, state => do
    let next ← divideStep args state
    divideLoop args rounds next

private theorem divideLoop_value (args : BitVec.DivModArgs w) (rounds : ℕ) (state : BitVec.DivModState w) :
    (divideLoop args rounds state).value = BitVec.divRec rounds args state := by
  induction rounds generalizing state with
  | zero => rfl
  | succ r ih =>
    simp only [divideLoop, Counted.bind_value, divideStep_value, ih, BitVec.divRec_succ]

private theorem divideLoop_work_le (args : BitVec.DivModArgs w) (rounds : ℕ) (state : BitVec.DivModState w) :
    (divideLoop args rounds state).work ≤ rounds * (28 * w + 8) := by
  induction rounds generalizing state with
  | zero => simp [divideLoop]
  | succ r ih =>
    change (divideStep args state).work + (divideLoop args r (divideStep args state).value).work ≤
      (r + 1) * (28 * w + 8)
    calc
      _ ≤ (28 * w + 8) + r * (28 * w + 8) := Nat.add_le_add (divideStep_work_le _ _) (ih _)
      _ = _ := by rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]

/-- Divide by a positive word and return both quotient and remainder. -/
def divideWithWork (x d : BitVec w) : Counted (BitVec w × BitVec w) :=
  (fun state => (state.q, state.r)) <$> divideLoop ⟨x, d⟩ w (BitVec.DivModState.init w)

theorem divideWithWork_value (x d : BitVec w) (hd : 0 < d) :
    (divideWithWork x d).value = (x / d, x % d) := by
  simp only [divideWithWork, Counted.map_value, divideLoop_value]
  exact Prod.ext (BitVec.udiv_eq_divRec hd).symm (BitVec.umod_eq_divRec hd).symm

theorem divideWithWork_work_le (x d : BitVec w) : (divideWithWork x d).work ≤ w * (28 * w + 8) :=
  divideLoop_work_le ..

private theorem divisor_pos {m n : ℕ} (i : Fin (m * n)) : 0 < n := by
  apply Nat.pos_of_ne_zero
  intro h
  have hz : m * n = 0 := by rw [h, Nat.mul_zero]
  exact Nat.not_lt_zero _ (i.isLt.trans_eq hz)

private theorem divisor_le_size {m n : ℕ} (i : Fin (m * n)) : n ≤ m * n := by
  have hm : 0 < m := by
    apply Nat.pos_of_ne_zero
    intro hm
    simpa only [hm, Nat.zero_mul, Nat.not_lt_zero] using i.isLt
  exact Nat.le_mul_of_pos_left _ hm

private theorem productDiv_nat {m n : ℕ} (i : Fin (m * n))
    (hi : i.val < 2 ^ w) (hn : n < 2 ^ w) :
    let q := (divideWithWork (BitVec.ofNat w i.val) (BitVec.ofNat w n)).value
    q.1.toNat = i.val / n ∧ q.2.toNat = i.val % n := by
  have hd : 0 < BitVec.ofNat w n := by
    change 0 % 2 ^ w < n % 2 ^ w
    simpa only [Nat.zero_mod, Nat.mod_eq_of_lt hn] using divisor_pos i
  simp only [divideWithWork_value _ _ hd, BitVec.toNat_udiv, BitVec.toNat_umod, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hn, true_and]

/-- Split the row-major ordinal with a divisor that fits the supplied word width. -/
def splitProductWithWork {m n : ℕ} (i : Fin (m * n)) (h : m * n < 2 ^ w) :
    Counted (Fin m × Fin n) :=
  let qr := divideWithWork (BitVec.ofNat w i.val) (BitVec.ofNat w n)
  have value := productDiv_nat i (i.isLt.trans h) ((divisor_le_size i).trans_lt h)
  let quotient : Fin m := ⟨qr.value.1.toNat, by
    rw [value.1]
    exact (finProdFinEquiv.symm i).1.isLt⟩
  let remainder : Fin n := ⟨qr.value.2.toNat, by
    rw [value.2]
    exact (finProdFinEquiv.symm i).2.isLt⟩
  ⟨(quotient, remainder), qr.work⟩

theorem splitProductWithWork_value {m n : ℕ} (i : Fin (m * n)) (h : m * n < 2 ^ w) :
    (splitProductWithWork i h).value = finProdFinEquiv.symm i := by
  have value := productDiv_nat i (i.isLt.trans h) ((divisor_le_size i).trans_lt h)
  exact Prod.ext (Fin.ext value.1) (Fin.ext value.2)

theorem splitProductWithWork_work_le {m n : ℕ} (i : Fin (m * n)) (h : m * n < 2 ^ w) :
    (splitProductWithWork i h).work ≤ w * (28 * w + 8) :=
  divideWithWork_work_le ..

/-- Measure the two operands and split the index by binary division. -/
def splitProductOrdinalWithWork {m n : ℕ} (i : Fin (m * n)) : Counted (Fin m × Fin n) :=
  let ordinalWidth := ordinalWidthWithWork i.val
  let divisorWidth := ordinalWidthWithWork n
  let width := max ordinalWidth.value divisorWidth.value
  let left := copyWordWithWork width i.val
  let right := copyWordWithWork width n
  let divided := divideWithWork left.value right.value
  have hi : i.val < 2 ^ width := (lt_ordinalWidth_pow _).trans_le
    (Nat.pow_le_pow_right (by decide) (le_max_left _ _))
  have hn : n < 2 ^ width := (lt_ordinalWidth_pow _).trans_le
    (Nat.pow_le_pow_right (by decide) (le_max_right _ _))
  have hEq : divided.value = (divideWithWork (BitVec.ofNat width i.val) (BitVec.ofNat width n)).value := by
    simp only [divided, left, right, copyWordWithWork_value]
  have value := productDiv_nat i hi hn
  let quotient : Fin m := ⟨divided.value.1.toNat, by
    rw [hEq, value.1]
    exact (finProdFinEquiv.symm i).1.isLt⟩
  let remainder : Fin n := ⟨divided.value.2.toNat, by
    rw [hEq, value.2]
    exact (finProdFinEquiv.symm i).2.isLt⟩
  ⟨(quotient, remainder), ordinalWidth.work + divisorWidth.work + left.work + right.work +
    divided.work + 4 * (width + 1)⟩

theorem splitProductOrdinalWithWork_value {m n : ℕ} (i : Fin (m * n)) :
    (splitProductOrdinalWithWork i).value = finProdFinEquiv.symm i := by
  let w := max (ordinalWidthWithWork i.val).value (ordinalWidthWithWork n).value
  have hi : i.val < 2 ^ w := (lt_ordinalWidth_pow _).trans_le
    (Nat.pow_le_pow_right (by decide) (le_max_left _ _))
  have hn : n < 2 ^ w := (lt_ordinalWidth_pow _).trans_le
    (Nat.pow_le_pow_right (by decide) (le_max_right _ _))
  have value := productDiv_nat i hi hn
  apply Prod.ext <;> apply Fin.ext <;>
    simp only [splitProductOrdinalWithWork, copyWordWithWork_value]
  · exact value.1
  · exact value.2

/-- Join by the usual row-major order and split with the binary recurrence. -/
def binaryProductOrder (m n : ℕ) : Fin m × Fin n ≃ Fin (m * n) where
  toFun := finProdFinEquiv
  invFun i := (splitProductOrdinalWithWork i).value
  left_inv p := (splitProductOrdinalWithWork_value (finProdFinEquiv p)).trans
    (Equiv.symm_apply_apply finProdFinEquiv p)
  right_inv i := (congrArg finProdFinEquiv (splitProductOrdinalWithWork_value i)).trans
    (Equiv.apply_symm_apply finProdFinEquiv i)

theorem binaryProductOrder_eq (m n : ℕ) : binaryProductOrder m n = finProdFinEquiv :=
  Equiv.ext fun _ => rfl

/-- A common budget for measuring and operating on a binary position. -/
def indexWorkBound (size : ℕ) : ℕ := 60 * (Nat.clog 2 (size + 1) + 1) ^ 2

theorem indexWorkBound_mono : Monotone indexWorkBound := by
  intro a b hab
  have h := Nat.clog_mono_right 2 (Nat.add_le_add_right hab 1)
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.add_le_add_right h 1) 2)

theorem splitProductOrdinalWithWork_index_bound {m n : ℕ} (i : Fin (m * n)) :
    (splitProductOrdinalWithWork i).work ≤ indexWorkBound (m * n) := by
  let a := ordinalWidthWithWork i.val
  let b := ordinalWidthWithWork n
  let w := max a.value b.value
  have ha : a.work ≤ 16 * (w + 1) ^ 2 := (ordinalWidthWithWork_work_le _).trans
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.add_le_add_right (le_max_left _ _) 1) 2))
  have hb : b.work ≤ 16 * (w + 1) ^ 2 := (ordinalWidthWithWork_work_le _).trans
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.add_le_add_right (le_max_right _ _) 1) 2))
  have hw : w ≤ Nat.clog 2 (m * n + 1) := by
    dsimp only [w, a, b]
    simp only [ordinalWidthWithWork_value]
    exact max_le (Nat.clog_mono_right 2 (Nat.add_le_add_right i.isLt.le 1))
      (Nat.clog_mono_right 2 (Nat.add_le_add_right (divisor_le_size i) 1))
  let lhs := copyWordWithWork w i.val
  let rhs := copyWordWithWork w n
  change a.work + b.work + lhs.work + rhs.work + (divideWithWork lhs.value rhs.value).work + 4 * (w + 1) ≤ _
  rw [show lhs.work = 2 * w from copyWordWithWork_work .., show rhs.work = 2 * w from copyWordWithWork_work ..]
  calc
    _ ≤ 16 * (w + 1) ^ 2 + 16 * (w + 1) ^ 2 + 2 * w + 2 * w +
        w * (28 * w + 8) + 4 * (w + 1) :=
      Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add_right (Nat.add_le_add_right
        (Nat.add_le_add ha hb) _) _) (divideWithWork_work_le ..)) _
    _ ≤ 60 * (w + 1) ^ 2 := by
      have hmul : w * (28 * w + 8) = 28 * w ^ 2 + 8 * w := by
        rw [Nat.mul_add, Nat.mul_comm w (28 * w), Nat.mul_assoc 28 w w,
          ← Nat.pow_two w, Nat.mul_comm w 8]
      rw [hmul]
      simp only [Nat.pow_two, Nat.mul_add, Nat.add_mul, Nat.mul_one, Nat.one_mul]
      omega
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.add_le_add_right hw 1) 2)

theorem splitProductOrdinalWithWork_work_le {m n : ℕ} (i : Fin (m * n)) (h : m * n < 2 ^ w) :
    (splitProductOrdinalWithWork i).work ≤ 60 * (w + 1) ^ 2 := by
  have hw : Nat.clog 2 (m * n + 1) ≤ w := Nat.clog_le_of_le_pow h
  exact (splitProductOrdinalWithWork_index_bound i).trans
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.add_le_add_right hw 1) 2))

private def reverseOrdinalWord {size : ℕ} (i : Fin size) :
    Counted (BitVec (ordinalWidthWithWork size).value) :=
  let width := ordinalWidthWithWork size
  let bound := copyWordWithWork width.value size
  let position := copyWordWithWork width.value i.val
  let last := addSub true bound.value 1
  let out := addSub true last.value position.value
  ⟨out.value, width.work + bound.work + position.work + last.work + out.work + 4⟩

private theorem reverseOrdinalWord_value {size : ℕ} (i : Fin size) :
    (reverseOrdinalWord i).value.toNat = i.rev.val := by
  let w := (ordinalWidthWithWork size).value
  let bound := (copyWordWithWork w size).value
  let place := (copyWordWithWork w i.val).value
  let last := (addSub true bound 1).value
  have h : size < 2 ^ w := by
    rw [show w = Nat.clog 2 (size + 1) from ordinalWidthWithWork_value _]
    exact Nat.le_pow_clog (by decide) _
  have hb : bound.toNat = size := by
    simp only [bound, copyWordWithWork_value, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]
  have hp : place.toNat = i.val := by
    simp only [place, copyWordWithWork_value, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (i.isLt.trans h)]
  have hbpos : 0 < bound.toNat := hb.symm ▸ ((Nat.zero_le i.val).trans_lt i.isLt)
  have hlast : last.toNat = size - 1 := (decrement_toNat bound hbpos).trans (congrArg (· - 1) hb)
  have hle : place ≤ last := by
    rw [BitVec.le_def, hp, hlast]
    have hi := i.isLt
    omega
  change (addSub true last place).value.toNat = i.rev.val
  rw [addSub_value, if_pos (show true = true from rfl), BitVec.toNat_sub_of_le hle, hlast, hp]
  change size - 1 - i.val = size - (i.val + 1)
  omega

/-- Reverse a position using two measured subtractions on the index word. -/
def reverseOrdinalWithWork {size : ℕ} (i : Fin size) : Counted (Fin size) :=
  let out := reverseOrdinalWord i
  ⟨⟨out.value.toNat, by
    rw [reverseOrdinalWord_value i]
    exact i.rev.isLt⟩, out.work⟩

theorem reverseOrdinalWithWork_value {size : ℕ} (i : Fin size) :
    (reverseOrdinalWithWork i).value = i.rev :=
  Fin.ext (reverseOrdinalWord_value i)

theorem reverseOrdinalWithWork_work_le {size : ℕ} (i : Fin size) :
    (reverseOrdinalWithWork i).work ≤ indexWorkBound size := by
  let width := ordinalWidthWithWork size
  let w := width.value
  have hm : width.work ≤ 16 * (w + 1) ^ 2 := ordinalWidthWithWork_work_le _
  simp only [reverseOrdinalWithWork, reverseOrdinalWord, copyWordWithWork_work, addSub_work, indexWorkBound]
  rw [← ordinalWidthWithWork_value]
  change width.work + 2 * w + 2 * w + 12 * w + 12 * w + 4 ≤ 60 * (w + 1) ^ 2
  have hlin : w + 1 ≤ (w + 1) ^ 2 := Nat.le_self_pow (by decide) _
  omega

/-- A uniform budget for indices in a family with at most c * n * log₂ n records. -/
def indexWorkConstant (c : ℕ) : ℕ := 60 * (Nat.clog 2 (c + 1) + 5) ^ 2

theorem indexWorkBound_block {c n size : ℕ} (hlog : 0 < Nat.log 2 n)
    (hsize : size ≤ c * n * Nat.log 2 n) :
    indexWorkBound size ≤ indexWorkConstant c * (Nat.log 2 n) ^ 2 := by
  let L := Nat.log 2 n
  let b := Nat.clog 2 (c + 1)
  let v := b + 2 * (L + 1)
  let W := b + 4
  let w := Nat.clog 2 (size + 1)
  have hn : n < 2 ^ (L + 1) := Nat.lt_pow_succ_log_self (by decide) n
  have hh : L ≤ 2 ^ (L + 1) :=
    (Nat.lt_two_pow_self (n := L)).le.trans (Nat.pow_le_pow_right (by decide) (Nat.le_succ L))
  have hc : c < 2 ^ b := Nat.le_pow_clog (by decide) _
  have hv : size < 2 ^ v := calc
    _ ≤ c * n * L := hsize
    _ ≤ c * 2 ^ (L + 1) * 2 ^ (L + 1) :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ hn.le) hh
    _ < (2 ^ b) * 2 ^ (L + 1) * 2 ^ (L + 1) :=
      Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_right hc (Nat.pow_pos (by decide)))
        (Nat.pow_pos (by decide))
    _ = _ := by
      have hv' : v = b + (L + 1) + (L + 1) := by dsimp only [v]; omega
      simp only [hv', Nat.pow_add]
  have hwidth : w ≤ W * L := calc
    _ ≤ v := Nat.clog_le_of_le_pow hv
    _ ≤ b * L + 4 * L := by
      dsimp only [v]
      exact Nat.add_le_add (Nat.le_mul_of_pos_right _ hlog) (by omega)
    _ = _ := by rw [show W = b + 4 from rfl, Nat.add_mul]
  have hwidth' : w + 1 ≤ (W + 1) * L := calc
    _ ≤ W * L + 1 * L := Nat.add_le_add hwidth (Nat.le_mul_of_pos_right _ hlog)
    _ = _ := (Nat.add_mul W 1 L).symm
  calc
    _ ≤ 60 * ((W + 1) * L) ^ 2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hwidth' 2)
    _ = _ := by
      change _ = 60 * (W + 1) ^ 2 * L ^ 2
      simp only [Nat.mul_pow, Nat.mul_assoc]

end QLDPCEncoding.BinaryWordWork
