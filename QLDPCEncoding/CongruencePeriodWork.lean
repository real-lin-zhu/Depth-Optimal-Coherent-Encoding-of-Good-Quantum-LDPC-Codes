import QLDPCEncoding.BinaryCardinalityWork
import QLDPCEncoding.CongruenceFamilyAddresses
import QLDPCEncoding.CongruencePackedArithmetic

/-!
# Binary preparation of the inverse round count

Compute the exponent using the width of the local dimension bound. Form
the power of two by writing a high bit followed by the measured zero word.
-/

namespace QLDPCEncoding.CongruenceSeed.SLThreeAddress

open BinaryWordWork

private def periodExponentWithWork (t r : ℕ) : Counted ℕ :=
  let base := ordinalWidthWithWork ((r <<< 1) - 1)
  let exponent := base.value + (t <<< 3)
  ⟨exponent, base.work + 16 * (2 * r + 1) + 16 * (exponent + 1)⟩

private theorem periodExponentWithWork_value (t r : ℕ) :
    (periodExponentWithWork t r).value = familyPeriodExponent t r := by
  have hBase : Nat.clog 2 ((r <<< 1) - 1 + 1) = Nat.clog 2 (2 * r) := by
    by_cases hr : r = 0
    · subst r
      decide
    · rw [Nat.shiftLeft_eq]
      congr 1
      omega
  simp only [periodExponentWithWork, ordinalWidthWithWork_value]
  rw [hBase]
  simp only [familyPeriodExponent, Nat.shiftLeft_eq]
  omega

/-- Form the binary round count while charging for the exponent and bit writes. -/
def familyPeriodWithWork (t r : ℕ) : Counted ℕ :=
  let exponent := periodExponentWithWork t r
  let period := powerOfTwoWithWork exponent.value
  ⟨period.value, exponent.work + period.work⟩

theorem familyPeriodWithWork_value (t r : ℕ) :
    (familyPeriodWithWork t r).value = 2 ^ familyPeriodExponent t r := by
  simp only [familyPeriodWithWork, powerOfTwoWithWork_value, periodExponentWithWork_value]

theorem familyPeriodWithWork_work_le (t r : ℕ) :
    (familyPeriodWithWork t r).work ≤ 2100 * (2 * r + 2) ^ 3 * (2 ^ (8 * t)) ^ 2 := by
  let e := (periodExponentWithWork t r).value
  let w := 8 * t + 1
  let h := 2 ^ (8 * t)
  let B := 2 * r + 2
  let cap := B ^ 3 * h ^ 2
  let base := ordinalWidthWithWork ((r <<< 1) - 1)
  have hBase : base.value + 1 ≤ 2 * r + 1 := by
    have hb := ordinalWidth_le_size ((r <<< 1) - 1)
    dsimp only [base]
    rw [Nat.shiftLeft_eq] at hb ⊢
    omega
  have hExp : e + 1 ≤ B * w := calc
    _ = Nat.clog 2 (2 * r) + w := by
      rw [show e = familyPeriodExponent t r from periodExponentWithWork_value t r]
      rfl
    _ ≤ 2 * r + w := Nat.add_le_add_right (Nat.clog_le_of_le_pow Nat.lt_two_pow_self.le) _
    _ ≤ 2 * r * w + w :=
      Nat.add_le_add_right (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)) _
    _ = (2 * r + 1) * w := by rw [Nat.add_mul, Nat.one_mul]
    _ ≤ _ := Nat.mul_le_mul_right _ (by dsimp only [B]; omega)
  have hh : 0 < h := Nat.pow_pos (by decide)
  have hw : w ≤ h := Nat.lt_two_pow_self
  have hCube : w ^ 3 ≤ h ^ 2 := calc
    _ = w ^ 2 * w := by ring
    _ ≤ h * h := Nat.mul_le_mul (PackedArithmetic.seedWidth_sq_le t) hw
    _ = _ := (pow_two h).symm
  have he : (e + 1) ^ 3 ≤ cap := calc
    _ ≤ (B * w) ^ 3 := Nat.pow_le_pow_left hExp 3
    _ = B ^ 3 * w ^ 3 := Nat.mul_pow B w 3
    _ ≤ _ := Nat.mul_le_mul_left _ hCube
  have he' : e + 1 ≤ cap := (Nat.le_self_pow (by decide) _).trans he
  have hCap : B ^ 2 ≤ cap :=
    (Nat.pow_le_pow_right (Nat.succ_pos _) (by decide : 2 ≤ 3)).trans
      (Nat.le_mul_of_pos_right _ (Nat.pow_pos hh))
  have hLocal : 2 * r + 1 ≤ cap :=
    (show 2 * r + 1 ≤ B by omega).trans ((Nat.le_self_pow (by decide) _).trans hCap)
  have hWidth : base.work ≤ 16 * cap :=
    (ordinalWidthWithWork_work_le _).trans (Nat.mul_le_mul_left _
      ((Nat.pow_le_pow_left (hBase.trans (by omega : 2 * r + 1 ≤ B)) 2).trans hCap))
  have hPeriod : (powerOfTwoWithWork e).work ≤ 2040 * cap :=
    (powerOfTwoWithWork_work_le e).trans (Nat.mul_le_mul_left _ he)
  rw [Nat.mul_assoc]
  change base.work + 16 * (2 * r + 1) + 16 * (e + 1) + (powerOfTwoWithWork e).work ≤ 2100 * cap
  omega

end QLDPCEncoding.CongruenceSeed.SLThreeAddress
