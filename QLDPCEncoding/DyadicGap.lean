import QLDPCEncoding.EvaluationParameters
import QLDPCEncoding.TowerCost

namespace QLDPCEncoding.FastLine
open AdditiveFFT Filter
def gapIndex (L : ℕ) := (L+1)/2 + Nat.clog 2 (L-2+2) + 7

noncomputable section

theorem sixth (L : ℕ) (hl : 256 ≤ L) : 2^34*L^6 ≤ 2^L := by
  induction L,hl using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    rw [pow_succ 2 n]
    have h := Nat.pow_le_pow_left (show 16*(n+1) ≤ 17*n by omega) 6
    rw [mul_pow,mul_pow] at h
    omega

theorem gapIndex_spec (m L : ℕ) (hm : 2^256 ≤ m) (he : L = Nat.clog 2 (m+2)) :
    let k := gapIndex L
    256 ≤ L ∧ 256*Real.sqrt m*L ≤ (2:ℝ)^(k+1) ∧
      (2:ℝ)^(k+1) ≤ 2048*Real.sqrt m*L ∧ 16*L^2*2^(k+1) < m := by
  obtain ⟨hm',hl,hu⟩ := logFacts he
  have hL : 256 ≤ L := Nat.pow_le_pow_iff_right (by decide : 1 < 2) |>.mp (by omega)
  let j := Nat.clog 2 (L-2+2)
  obtain ⟨ha,_,hb⟩ := logFacts (m := L-2) (L := j) rfl
  rw [Nat.sub_add_cancel (by omega : 2 ≤ L)] at ha hb
  let i := (L+1)/2
  have hi : m ≤ (2^i)^2 := by
    rw [← pow_mul]
    exact (show m ≤ 2^L by omega).trans (Nat.pow_le_pow_right (by decide) (by unfold i; omega))
  have hi' : (2^i)^2 ≤ 8*m := by
    rw [← pow_mul]
    have h := Nat.pow_le_pow_right (by decide : 0 < 2) (show i*2 ≤ L+1 by unfold i; omega)
    rw [pow_succ] at h
    omega
  have ht : Real.sqrt m ≤ (2:ℝ)^i := by
    apply (Real.sqrt_le_iff).mpr
    exact ⟨by positivity,by exact_mod_cast hi⟩
  have ht' : (2:ℝ)^i ≤ 4*Real.sqrt m := by
    have h : ((2:ℝ)^i)^2 ≤ 8*m := by exact_mod_cast hi'
    nlinarith [Real.sq_sqrt (Nat.cast_nonneg m),Real.sqrt_nonneg m]
  have hj : (L:ℝ) ≤ 2^j := by exact_mod_cast ha
  have hj' : (2:ℝ)^j ≤ 2*L := by exact_mod_cast hb
  have eq : (2:ℝ)^(i+j+7+1) = 256*2^i*2^j := by rw [pow_add _ _ 1,pow_add,pow_add]; ring
  have ub : (2:ℝ)^(i+j+7+1) ≤ 2048*Real.sqrt m*L := by
    rw [eq]
    exact (mul_le_mul (mul_le_mul_of_nonneg_left ht' (by norm_num : (0:ℝ) ≤ 256))
      hj' (by positivity) (by positivity)).trans_eq (by ring)
  simp only [show gapIndex L = i+j+7 from rfl]
  refine ⟨hL,by rw [eq]; gcongr,ub,?_⟩
  have hs : 2^32*L^6 ≤ m := by have := sixth L hL; omega
  have hs' : (65536:ℝ)*L^3 ≤ Real.sqrt m := by
    apply (Real.le_sqrt (by positivity) (by positivity)).mpr
    convert (show (2:ℝ)^32*L^6 ≤ m by exact_mod_cast hs) using 1
    ring
  have hx := mul_le_mul_of_nonneg_right hs' (Real.sqrt_nonneg m)
  rw [Real.mul_self_sqrt (by positivity)] at hx
  have hz := mul_le_mul_of_nonneg_left ub (by positivity : (0:ℝ) ≤ 16*L^2)
  have H : (16:ℝ)*L^2*2^(i+j+7+1) < m := by
    have : (0:ℝ) < m := by exact_mod_cast (show 0 < m by omega)
    linarith
  exact_mod_cast H

theorem dyadicGap (m L : ℕ) (hm : 2^256 ≤ m) (he : L = Nat.clog 2 (m+2)) :
    256 ≤ L ∧ ∃ k : ℕ, 256*Real.sqrt m*L ≤ (2:ℝ)^(k+1) ∧
      (2:ℝ)^(k+1) ≤ 2048*Real.sqrt m*L ∧ 16*L^2*2^(k+1) < m := by
  obtain ⟨hl,hlo,hhi,hfit⟩ := gapIndex_spec m L hm he
  exact ⟨hl,gapIndex L,hlo,hhi,hfit⟩

end
end QLDPCEncoding.FastLine
