import QLDPCEncoding.TowerInverse

namespace QLDPCEncoding.FastLine
open Filter Real
noncomputable section

theorem natLogBound (m : ℕ) {x : ℝ} (h : (2:ℝ)^m ≤ x) :
    (m:ℝ) ≤ 2*Real.log x := by
  have h₁ := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2⁻¹)
  rw [Real.log_inv] at h₁
  have h₂ := Real.log_le_log (by positivity) h
  rw [Real.log_pow] at h₂
  nlinarith [Nat.cast_nonneg (α := ℝ) m]

theorem depthScale (m N : ℕ) (h : m ≤ Nat.log 2 N) (hn : 0 < N) :
    (m:ℝ) ≤ 2*Real.log N := by
  apply natLogBound
  exact_mod_cast (Nat.pow_le_pow_right (by decide : 0 < 2) h).trans (Nat.pow_log_le_self 2 hn.ne')

theorem gateScale (C : ℕ) (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ m f : ℕ, m ≤ Nat.log 2 N →
      (f:ℝ) ≤ 32768*Real.sqrt m*(Nat.clog 2 (m+2):ℝ)^3 →
      ((C*N*(1+f):ℕ):ℝ) ≤ N * Real.log N ^ ((1/2:ℝ)+ε) := by
  let D := ((C:ℝ)+1)*2^28
  have hd : 0 < D := by unfold D; positivity
  have ho := (isLittleO_log_rpow_rpow_atTop (3:ℝ) he).bound (inv_pos.mpr hd)
  have ht : Tendsto (fun N : ℕ => Real.log N) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [ht.eventually ho,ht.eventually_ge_atTop 1,
    (Real.tendsto_log_atTop.comp ht).eventually_ge_atTop 1,eventually_ge_atTop 1]
    with N h hx hy hn m f hm hf
  let x := Real.log N
  change 1 ≤ Real.log x at hy
  change 1 ≤ x at hx
  have hp : 0 < x := by linarith
  have hq : 0 ≤ Real.log x := by linarith
  have hu : (m:ℝ) ≤ 2*x := depthScale m N hm hn
  have hs : Real.sqrt m ≤ 2*Real.sqrt x := by
    apply (Real.sqrt_le_iff).mpr
    exact ⟨by positivity,by nlinarith [Real.sq_sqrt hp.le]⟩
  have hr : 1 ≤ Real.sqrt x := by simpa using Real.sqrt_le_sqrt hx
  let L := Nat.clog 2 (m+2)
  have hl : (L:ℝ) ≤ 8*Real.log x := by
    have hz : (2:ℝ)^L ≤ 2*((m:ℝ)+2) := by
      exact_mod_cast (AdditiveFFT.logFacts (m := m) (L := L) rfl).2.2
    have hw := natLogBound L (show (2:ℝ)^L ≤ 2^3*x by linarith)
    rw [Real.log_mul (by norm_num) hp.ne',Real.log_pow] at hw
    have hl₂ := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)
    norm_num at hw
    linarith
  change ‖Real.log x ^ (3:ℝ)‖ ≤ D⁻¹ * ‖x ^ ε‖ at h
  rw [show (3:ℝ) = ((3:ℕ):ℝ) by norm_num,Real.rpow_natCast,Real.norm_eq_abs,
    Real.norm_eq_abs,abs_of_nonneg (by positivity),abs_of_nonneg (by positivity)] at h
  have hD := (le_inv_mul_iff₀ hd).mp h
  have h₁ : (f:ℝ) ≤ 32768*(2*Real.sqrt x)*(8*Real.log x)^3 := by
    apply hf.trans
    unfold L at hl
    gcongr
  have h₂ : 1 ≤ Real.sqrt x*(Real.log x)^3 :=
    one_le_mul_of_one_le_of_one_le hr (one_le_pow₀ hy)
  have hb : 1+(f:ℝ) ≤ 2^28*(Real.sqrt x*(Real.log x)^3) := by linarith
  push_cast
  rw [Real.rpow_add hp,← Real.sqrt_eq_rpow]
  calc
    _ ≤ ((C:ℝ)+1)*N*(2^28*(Real.sqrt x*(Real.log x)^3)) := by gcongr; linarith
    _ = N * (Real.sqrt x * (D*(Real.log x)^3)) := by unfold D; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hD (by positivity)) (by positivity)

end
end QLDPCEncoding.FastLine
