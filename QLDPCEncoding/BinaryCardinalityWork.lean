import QLDPCEncoding.OrdinalTableWork

/-!
# Counted binary cardinalities

Use an extra high bit for a full sum. To write a power of two, write
the low zero bits with the measured cursor and prepend the high bit.
-/

namespace QLDPCEncoding.BinaryWordWork

def addNatWithWork (x y : ℕ) : Counted ℕ :=
  let wx := ordinalWidthWithWork x
  let wy := ordinalWidthWithWork y
  let width := max wx.value wy.value + 1
  let lhs := copyWordWithWork width x
  let rhs := copyWordWithWork width y
  let sum := addSub false lhs.value rhs.value
  ⟨sum.value.toNat, wx.work + wy.work + lhs.work + rhs.work + sum.work + 4 * (width + 1)⟩

theorem addNatWithWork_value (x y : ℕ) : (addNatWithWork x y).value = x + y := by
  let w := max (ordinalWidthWithWork x).value (ordinalWidthWithWork y).value
  have hx : x < 2 ^ w := (lt_ordinalWidth_pow _).trans_le
    (Nat.pow_le_pow_right (by decide) (le_max_left _ _))
  have hy : y < 2 ^ w := (lt_ordinalWidth_pow _).trans_le
    (Nat.pow_le_pow_right (by decide) (le_max_right _ _))
  have hle : 2 ^ w ≤ 2 ^ (w + 1) := Nat.pow_le_pow_right (by decide) (Nat.le_succ _)
  have hsum : x + y < 2 ^ (w + 1) := by rw [pow_succ, Nat.mul_two]; omega
  change (addSub false (copyWordWithWork (w + 1) x).value
    (copyWordWithWork (w + 1) y).value).value.toNat = _
  simp only [addSub_value, Bool.false_eq_true, if_false, copyWordWithWork_value, BitVec.toNat_add,
    BitVec.toNat_ofNat, Nat.mod_eq_of_lt (hx.trans_le hle), Nat.mod_eq_of_lt (hy.trans_le hle),
    Nat.mod_eq_of_lt hsum]

theorem addNatWithWork_work_le_of_fits {x y width : ℕ} (hx : x < 2 ^ width) (hy : y < 2 ^ width) :
    (addNatWithWork x y).work ≤ 60 * (width + 1) ^ 2 := by
  let wx := ordinalWidthWithWork x
  let wy := ordinalWidthWithWork y
  let w := max wx.value wy.value + 1
  let B := width + 1
  have hX : wx.value ≤ width := (ordinalWidthWithWork_value x).trans_le (Nat.clog_le_of_le_pow hx)
  have hY : wy.value ≤ width := (ordinalWidthWithWork_value y).trans_le (Nat.clog_le_of_le_pow hy)
  have hw : w ≤ B := Nat.add_le_add_right (max_le hX hY) 1
  have hleft : wx.work ≤ 16 * B ^ 2 := (ordinalWidthWithWork_work_le _).trans
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.add_le_add_right hX 1) 2))
  have hright : wy.work ≤ 16 * B ^ 2 := (ordinalWidthWithWork_work_le _).trans
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.add_le_add_right hY 1) 2))
  have hlin : B ≤ B ^ 2 := Nat.le_self_pow (by decide) _
  have hone : 1 ≤ B := Nat.succ_pos _
  change wx.work + wy.work + (copyWordWithWork w x).work + (copyWordWithWork w y).work +
    (addSub false (copyWordWithWork w x).value (copyWordWithWork w y).value).work + 4 * (w + 1) ≤ 60 * B ^ 2
  simp only [copyWordWithWork_work, addSub_work]
  omega

def powerOfTwoWithWork (exponent : ℕ) : Counted ℕ :=
  let zeros := Counted.bitVecOfFnWithWork (fun _ : Fin exponent => pure false)
  let result := BitVec.cons true zeros.value
  ⟨result.toNat, zeros.work + (12 * (exponent + 1) + 4)⟩

theorem powerOfTwoWithWork_value (exponent : ℕ) :
    (powerOfTwoWithWork exponent).value = 2 ^ exponent := by
  let bit (_ : Fin exponent) : Counted Bool := pure false
  have hz : (Counted.bitVecOfFnWithWork bit).value = 0#exponent := by
    apply BitVec.eq_of_getLsbD_eq_iff.mpr
    intro j hj
    rw [Counted.bitVecOfFnWithWork_getLsbD bit ⟨j, hj⟩, BitVec.getLsbD_zero]
    rfl
  change (BitVec.cons true (Counted.bitVecOfFnWithWork bit).value).toNat = _
  simp only [hz, BitVec.toNat_cons, BitVec.toNat_zero, Bool.toNat_true, Nat.or_zero,
    Nat.shiftLeft_eq, Nat.one_mul]

theorem powerOfTwoWithWork_work_le (exponent : ℕ) :
    (powerOfTwoWithWork exponent).work ≤ 2040 * (exponent + 1) ^ 3 := by
  let bit (_ : Fin exponent) : Counted Bool := pure false
  have hz : (Counted.bitVecOfFnWithWork bit).work ≤ 2020 * (exponent + 1) ^ 3 :=
    Counted.bitVecOfFnWithWork_work_le bit 0 (fun _ => by simp [bit])
  have hlin : exponent + 1 ≤ (exponent + 1) ^ 3 := Nat.le_self_pow (by decide) _
  have hpos : 1 ≤ (exponent + 1) ^ 3 := (Nat.succ_pos _).trans_le hlin
  change (Counted.bitVecOfFnWithWork bit).work + (12 * (exponent + 1) + 4) ≤ _
  omega

end QLDPCEncoding.BinaryWordWork
