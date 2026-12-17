import QLDPCEncoding.PassPlan

namespace QLDPCEncoding.AdditiveFFT
open EvalTree

theorem passFactor_le {m L B : ℕ} (hl : L ≤ m) (hb : B ≤ m) (hm : 4 ≤ m) :
    2*passFactor L B ≤ m^20 := by
  have h : 2*passFactor L B ≤ 2*passFactor m m := by
    unfold passFactor passReads layerReads downDepth combineDepth unitCost combineSize
    dsimp only
    gcongr
  apply h.trans
  apply le_trans (b := 4^13*m^7)
  · have h₀ : 1 ≤ m^7 := Nat.one_le_pow _ _ (by omega)
    have h₁ : m ≤ m^7 := Nat.le_self_pow (by decide) _
    have h₂ := Nat.pow_le_pow_right (n := m) (by omega) (by decide : 2 ≤ 7)
    have h₃ := Nat.pow_le_pow_right (n := m) (by omega) (by decide : 3 ≤ 7)
    have h₄ := Nat.pow_le_pow_right (n := m) (by omega) (by decide : 4 ≤ 7)
    have h₅ := Nat.pow_le_pow_right (n := m) (by omega) (by decide : 5 ≤ 7)
    have h₆ := Nat.pow_le_pow_right (n := m) (by omega) (by decide : 6 ≤ 7)
    unfold passFactor passReads layerReads downDepth combineDepth unitCost combineSize
    dsimp only
    ring_nf
    omega
  · exact (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hm 13)).trans_eq (by rw [← pow_add])

end QLDPCEncoding.AdditiveFFT
