import QLDPCEncoding.FastEvaluation

namespace QLDPCEncoding.AdditiveFFT
noncomputable section
open EvalTree
variable {m L k : ℕ} {D : ℝ}

theorem logFacts (hL : L = Nat.clog 2 (m+2)) :
    m+2 ≤ 2^L ∧ 1 ≤ L ∧ 2^L ≤ 2*(m+2) := by
  have h : m+2 ≤ 2^L := (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mp hL.ge
  have hl : 1 ≤ L := by
    by_contra! hn
    rw [show L = 0 by omega,pow_zero] at h
    omega
  refine ⟨h,hl,?_⟩
  have he : ¬ m+2 ≤ 2^(L-1) := by
    rw [← Nat.clog_le_iff_le_pow (by decide : 1 < 2),← hL]
    omega
  rw [show L = L-1+1 by omega,pow_succ]
  omega

theorem quartic (hl : 64 ≤ L) : 4*L^4 ≤ 2^L := by
  induction L,hl using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    rw [pow_succ 2 n]
    have a : (n+1)^4 ≤ 2*n^4 := by
      have h := Nat.pow_le_pow_left (show 8*(n+1) ≤ 9*n by omega) 4
      rw [mul_pow,mul_pow] at h
      omega
    omega

theorem logBounds (hm : 1 ≤ m) (hl : 64 ≤ L) (hL : L = Nat.clog 2 (m+2)) :
    L^4 ≤ m ∧ 2^L ≤ 4*m ∧ Real.log m ≤ L ∧ Real.log (576*4^20) ≤ L := by
  obtain ⟨h₁,h₂,h₃⟩ := logFacts hL
  have h₄ := quartic hl
  have h₅ := Nat.pow_le_pow_left hl 4
  have hlog (x : ℝ) (hx : 0 < x) (h : x ≤ 2^L) : Real.log x ≤ L := by
    apply (Real.log_le_log hx h).trans
    rw [Real.log_pow]
    have := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)
    nlinarith
  refine ⟨by omega,by omega,hlog _ (by positivity) ?_,hlog _ (by positivity) ?_⟩
  · exact_mod_cast (show m ≤ 2^L by omega)
  · apply le_trans _ (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hl)
    norm_num

def intervalLength (m : ℕ) (D : ℝ) := ⌈1/(D/(16*m))⌉₊

theorem parameters (hm : 1 ≤ m) (hl : 64 ≤ L) (hL : L = Nat.clog 2 (m+2))
    (hk : D = (m:ℝ)/2-k) (hD : 128*Real.sqrt m*L ≤ D) :
    let B := intervalLength m D
    Settings m L B (2^m) D ∧ B*L^3 ≤ m ∧ B^2*L^2 ≤ m ∧ D/(16*m)*B ≤ 2 := by
  intro B
  obtain ⟨h₁,h₂,h₃,h₄⟩ := logBounds hm hl hL
  have hm' : (1:ℝ) ≤ m := by exact_mod_cast hm
  have hr : 1 ≤ Real.sqrt m := by simpa using Real.sqrt_le_sqrt hm'
  have hl' : (1:ℝ) ≤ L := by exact_mod_cast (show 1 ≤ L by omega)
  have hd : 8 ≤ D := by nlinarith
  have hp : 0 < D := by linarith
  have hmax : D ≤ (m:ℝ)/2 := by rw [hk]; simp
  let δ := D/(16*m)
  have hδ : 0 < δ := by unfold δ; positivity
  have hδ' : δ ≤ 1 := (div_le_iff₀ (by positivity : (0:ℝ) < 16*m)).mpr (by linarith)
  have hb : 1 ≤ δ*B := by rw [mul_comm]; exact (div_le_iff₀ hδ).mp (Nat.le_ceil _)
  have hb' : δ*B ≤ 2 := by
    have h := mul_le_mul_of_nonneg_left (Nat.ceil_lt_add_one (div_nonneg zero_le_one hδ.le)).le hδ.le
    rw [mul_add,mul_div_cancel₀ _ hδ.ne',mul_one] at h
    exact h.trans (by linarith)
  have hs : B^2*L^2 ≤ m := by
    have h : (B:ℝ)*L ≤ Real.sqrt m := by
      apply le_of_mul_le_mul_left _ (show 0 < Real.sqrt m by positivity)
      unfold δ at hb'
      rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity : (0:ℝ) < 16*m)] at hb'
      nlinarith [Real.sq_sqrt (Nat.cast_nonneg m),mul_le_mul_of_nonneg_right hD (Nat.cast_nonneg B)]
    have he := pow_le_pow_left₀ (by positivity) h 2
    rw [mul_pow,Real.sq_sqrt (Nat.cast_nonneg m)] at he
    exact_mod_cast he
  have ht : B*L^3 ≤ m := by
    have hc := Nat.mul_le_mul hs h₁
    nlinarith
  have he : L ≤ m := (Nat.le_self_pow (by decide : 4 ≠ 0) L).trans h₁
  refine ⟨⟨hm,by omega,he,h₂,?_,h₃,h₄,hD,hd,hb,by positivity⟩,ht,hs,hb'⟩
  have := (logFacts hL).1
  omega

end
end QLDPCEncoding.AdditiveFFT
