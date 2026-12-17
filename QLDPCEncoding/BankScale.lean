import QLDPCEncoding.BankInterval
import QLDPCEncoding.ForestCost

namespace QLDPCEncoding.AdditiveFFT.EvalTree
open PrefixAllocation

def bankWidth (m : ℕ) := (m+1)^4

theorem bankSize_le {m L B q rows gates batches : ℕ}
    (hm : 4 ≤ m) (hl : L ≤ m) (hb : B ≤ m) (hq : 1 ≤ q)
    (hr : rows ≤ q) (hg : gates ≤ unitCost L B*q) (hc : q*batches ≤ q+2*B*q) :
    bankSize q (B*combineDepth L) rows gates batches ≤ q*m^12 := by
  have ht : batches ≤ 1+2*B := by
    apply Nat.le_of_mul_le_mul_left _ hq
    exact hc.trans_eq (by ring)
  have hd : 3*q+2*(B*combineDepth L)+2 ≤ q*(5+2*(B*combineDepth L)) := by
    have := Nat.le_mul_of_pos_left (2*(B*combineDepth L)) hq
    nlinarith
  calc
    _ ≤ q+4*(unitCost L B*q)+(1+2*B)*(q*(5+2*(B*combineDepth L))) :=
      Nat.add_le_add (Nat.add_le_add hr (Nat.mul_le_mul_left 4 hg)) (Nat.mul_le_mul ht hd)
    _ = q*(1+4*unitCost L B+(1+2*B)*(5+2*(B*combineDepth L))) := by ring
    _ ≤ q*(1+4*unitCost m m+(1+2*m)*(5+2*(m*combineDepth m))) := by
      unfold unitCost combineSize combineDepth
      gcongr
    _ ≤ _ := by
      apply Nat.mul_le_mul_left
      apply le_trans (b := 4^8*m^4)
      · have h₀ : 1 ≤ m^4 := Nat.one_le_pow _ _ (by omega)
        have h₁ : m ≤ m^4 := Nat.le_self_pow (by decide) _
        have h₂ := Nat.pow_le_pow_right (n := m) (by omega) (by decide : 2 ≤ 4)
        have h₃ := Nat.pow_le_pow_right (n := m) (by omega) (by decide : 3 ≤ 4)
        unfold unitCost combineSize combineDepth
        ring_nf
        omega
      · exact (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hm 8)).trans_eq (by rw [← pow_add])

theorem bankBudget_scale {m size : ℕ} (hm : 4 ≤ m) (hs : size ≤ 2^m*m^12) :
    size * bankRate (bankWidth m) size ≤ 2^m*m^30 := by
  have hh : Nat.clog 2 size ≤ m + m*12 := by
    apply Nat.clog_le_of_le_pow
    rw [pow_add,pow_mul]
    exact hs.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left Nat.lt_two_pow_self.le 12))
  have hw : bankWidth m+1 ≤ m^7 := by
    have h := Nat.pow_le_pow_left (show m+1 ≤ 2*m by omega) 4
    rw [mul_pow] at h
    have he := Nat.mul_le_mul_right (m^4) (Nat.pow_le_pow_left hm 3)
    rw [← pow_add,show 3+4 = 7 from rfl] at he
    have : 1 ≤ m^4 := Nat.one_le_pow _ _ (by omega)
    unfold bankWidth
    omega
  have hc : 20*Nat.clog 2 size+50 ≤ m^7 := by
    have := Nat.mul_le_mul_right m (Nat.pow_le_pow_left hm 6)
    rw [pow_succ]
    omega
  have hh' : 1+bankWidth m ≤ m^7 := by omega
  have ht : bankRate (bankWidth m) size ≤ m^18 := by
    unfold bankRate unitBudget
    apply (Nat.add_le_add (Nat.mul_le_mul hc hw)
      (Nat.mul_le_mul_left 24 (Nat.pow_le_pow_left hh' 2))).trans
    rw [← pow_mul,← pow_add]
    have hd := Nat.mul_le_mul_right (m^14) (Nat.pow_le_pow_left hm 4)
    norm_num at hd ⊢
    rw [← pow_add] at hd
    norm_num at hd
    omega
  exact (Nat.mul_le_mul hs ht).trans_eq (by rw [mul_assoc,← pow_add])

end QLDPCEncoding.AdditiveFFT.EvalTree
