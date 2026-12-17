import QLDPCEncoding.FFTListingCost
import QLDPCEncoding.GroupPlan

namespace QLDPCEncoding.AdditiveFFT
open BinaryField

def groupFieldCost (u v : ℕ) :=
  if h : 1 < u then
    let s := Nat.clog 2 u
    let : NeZero s := ⟨(fieldSize u h).1.ne'⟩
    (generateField s (symbols u v s)).work
  else 0

theorem groupFieldCost_le {u v m : ℕ} (hm : 4 ≤ m) (hu : u ≤ m) (hv : v+1 ≤ m^22) :
    groupFieldCost u v ≤ m^88 := by
  unfold groupFieldCost
  split
  · rename_i h
    let s := Nat.clog 2 u
    let : NeZero s := ⟨(fieldSize u h).1.ne'⟩
    have hb : symbols u v s ≤ m^22 := by
      unfold symbols
      have hd := Nat.div_le_self (v-1) (u*s)
      omega
    apply (generateField_work (symbols u v s) (fieldSize u h).2.2).trans
    calc
      _ ≤ arithmeticBound (2*m) (m^22) := by
        unfold arithmeticBound BinaryField.bound productCost
        dsimp only
        gcongr
      _ ≤ 100000*m^31 := by
        have hpow (i : ℕ) (hi : i ≤ 31) : m^i ≤ m^31 :=
          Nat.pow_le_pow_right (by omega) hi
        unfold arithmeticBound BinaryField.bound productCost
        dsimp only
        linarith only [hpow 0 (by decide),hpow 1 (by decide),hpow 2 (by decide),
          hpow 3 (by decide),hpow 4 (by decide),hpow 5 (by decide),
          hpow 27 (by decide),hpow 28 (by decide),hpow 29 (by decide),hpow 30 (by decide)]
      _ ≤ _ := by
        rw [show 88 = 57+31 from rfl,pow_add]
        exact Nat.mul_le_mul_right _ ((show 100000 ≤ 4^57 by decide).trans
          (Nat.pow_le_pow_left hm _))
  · exact Nat.zero_le _

end QLDPCEncoding.AdditiveFFT
