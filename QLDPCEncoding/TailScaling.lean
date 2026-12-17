import QLDPCEncoding.FastKernel
import QLDPCEncoding.TowerCost

namespace QLDPCEncoding.FastLine
noncomputable section
open Finset TailEvaluation TailProjection AdditiveFFT

variable {m L j n z : ℕ}

theorem tailSaving (E : Finset (Finset (Fin m))) (hm : 1 ≤ m)
    (hL : L = Nat.clog 2 (m+2)) (hl : 64 ≤ L)
    (hgap : 256*Real.sqrt m*L ≤ (z:ℝ))
    (hc : capped E ((m-z)/2)) (hz : z ≤ m) :
    m^10 * E.card ≤ 2^m := by
  let a := (z:ℝ)/2
  have he : (E.card:ℝ) ≤ 2^m * Real.exp (-2*a^2/m) := by
    have h := tail (univ : Finset (Fin m)) a (by unfold a; positivity)
      (by simp; positivity) E (fun x _ => mem_powerset.mpr (subset_univ x)) 1 (by norm_num)
    simp only [card_univ,Fintype.card_fin,one_mul] at h
    apply h
    intro x hx
    have hi : (2:ℝ)*x.card+z ≤ m := by
      exact_mod_cast (show 2*x.card+z ≤ m by have := hc x hx; omega)
    unfold a
    linarith
  have hlog := (logBounds hm hl hL).2.2.1
  have hm' : (1:ℝ) ≤ m := by exact_mod_cast hm
  have hl' : (1:ℝ) ≤ L := by exact_mod_cast (show 1 ≤ L by omega)
  have h : 1 * (m:ℝ)^10 * Real.exp (-2*a^2/m) ≤ 1 := by
    apply absorb _ _ _ _ hm' (by norm_num)
    rw [le_div_iff₀ (by positivity : (0:ℝ) < m),Real.log_one]
    have hs := pow_le_pow_left₀ (by positivity) hgap 2
    rw [mul_pow,mul_pow,Real.sq_sqrt (Nat.cast_nonneg m)] at hs
    unfold a
    norm_num
    nlinarith [mul_le_mul_of_nonneg_right hlog (Nat.cast_nonneg m),
      mul_le_mul_of_nonneg_left (show (L:ℝ) ≤ (L:ℝ)^2 by nlinarith) (Nat.cast_nonneg m)]
  apply Nat.cast_le (α := ℝ) |>.mp
  push_cast
  nlinarith [mul_le_mul_of_nonneg_left he (by positivity : (0:ℝ) ≤ (m:ℝ)^10),
    mul_le_mul_of_nonneg_left h (by positivity : (0:ℝ) ≤ 2^m)]

theorem rankBounds (hm : 2 ≤ m) (hj : 1 ≤ j) (hu : j ≤ m^2) :
    let p := Nat.clog 2 (j*(m+1))
    let c := j*(m+1)
    p ≤ 4*m ∧ rankSpace c p ≤ 40*m^10 ∧ rankGates m j c p ≤ 1200*m^10 := by
  intro p c
  have hc : c ≤ 2*m^3 := by
    unfold c
    nlinarith [Nat.mul_le_mul_right (m+1) hu]
  have he : 2^p ≤ 4*m^3 := by
    by_cases h : p = 0
    · rw [h,pow_zero]; exact Nat.succ_le_of_lt (by positivity)
    have h₁ : ¬ c ≤ 2^(p-1) := by
      rw [← Nat.clog_le_iff_le_pow (by decide : 1 < 2)]
      change ¬p ≤ p-1
      omega
    rw [show p = p-1+1 by omega,pow_succ]
    omega
  have hp : p ≤ 4*m := by
    apply (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr
    have ht : m ≤ 2^m := (Nat.lt_two_pow_self).le
    calc
      c ≤ 2*m^3 := hc
      _ ≤ 2*(2^m)^3 := by gcongr
      _ = 2^(m*3+1) := by rw [pow_succ' 2 (m*3),pow_mul]
      _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)
  have pow (i : ℕ) (hi : i ≤ 10) : m^i ≤ m^10 :=
    Nat.pow_le_pow_right (by omega) hi
  have hx : c*2^p ≤ 8*m^10 :=
    (Nat.mul_le_mul hc he).trans (by nlinarith [pow 6 (by decide)])
  have hf : RowMap.copyCost c p ≤ 66*m^10 := by
    unfold RowMap.copyCost
    have ha : c * (2*(p*2^p)+1) ≤ 2*m^3*(2*(4*m*(4*m^3))+1) :=
      Nat.mul_le_mul hc (Nat.add_le_add_right (Nat.mul_le_mul_left 2 (Nat.mul_le_mul hp he)) 1)
    nlinarith [pow 7 (by decide),pow 3 (by decide)]
  have hy : c*c ≤ 4*m^10 := by nlinarith [Nat.mul_le_mul hc hc,pow 6 (by decide)]
  have ht : c*(1+2*m) ≤ 6*m^10 := by
    nlinarith [Nat.mul_le_mul_right (1+2*m) hc,pow 4 (by decide),pow 3 (by decide)]
  refine ⟨hp,?_,?_⟩
  · unfold rankSpace
    have := pow 3 (by decide)
    omega
  · unfold rankGates siteCost
    rw [mul_assoc 4 c]
    have := pow 2 (by decide)
    have := pow 3 (by decide)
    omega

theorem gapScale (hm : 1 ≤ m) (hz : 1 ≤ z) (hz' : z ≤ m)
    (hgap : 256*Real.sqrt m*L ≤ (z:ℝ)) :
    ⌈2^66 * evaluationScale m L ((m:ℝ)/2-((m-z)/2 : ℕ))⌉₊ ≤ 2^67*2^m*z := by
  have hs : (m:ℝ)*L^2 ≤ (z:ℝ)^2 := by
    have he := pow_le_pow_left₀ (by positivity) hgap 2
    rw [mul_pow,mul_pow,Real.sq_sqrt (Nat.cast_nonneg m)] at he
    nlinarith [show (0:ℝ) ≤ m*(L:ℝ)^2 by positivity]
  have hd : (z:ℝ)/2 ≤ (m:ℝ)/2-((m-z)/2 : ℕ) := by
    have h : (2:ℝ)*((m-z)/2 : ℕ) + z ≤ m := by exact_mod_cast (show 2*((m-z)/2)+z ≤ m by omega)
    linarith
  have he := TowerCost.evaluationCost ((2:ℝ)^m) m L z _ (by positivity) (by positivity) hs hd
  apply Nat.ceil_le.mpr
  push_cast
  unfold evaluationScale
  linarith

/-- Uniform in the matrix entries and in the fixed row count once the
channel count j is at most m². The input width is j times 2^m. -/
theorem solveBounds (hm : 2 ≤ m) (hj : 1 ≤ j) (hu : j ≤ m^2)
    (hL : L = Nat.clog 2 (m+2)) (_hl : 64 ≤ L)
    (hz : 1 ≤ z) (hz' : z ≤ m) (hgap : 256*Real.sqrt m*L ≤ (z:ℝ))
    (hn : m^10*n ≤ 2^m) :
    let c := solveBudget j m z n
    c.work ≤ 80*(j*2^m) ∧ c.gates ≤ 2^72*(j*2^m)*z ∧ c.depth ≤ 12000*m := by
  let p := Nat.clog 2 (j*(m+1))
  let q := 2^m
  let c := j*(m+1)
  have he : n ≤ q := (Nat.le_mul_of_pos_left n (by positivity : 0 < m^10)).trans hn
  have hf : m*n ≤ q :=
    (Nat.mul_le_mul_right n (Nat.le_self_pow (by decide : 10 ≠ 0) m)).trans hn
  have hb : q ≤ j*q := Nat.le_mul_of_pos_left _ hj
  have hy : j*n ≤ j*q := Nat.mul_le_mul_left _ he
  obtain ⟨hd,hw,hg⟩ := rankBounds hm hj hu
  have hw' : rankSpace c p*n ≤ 40*q :=
    (Nat.mul_le_mul_right n hw).trans (by rw [mul_assoc]; exact Nat.mul_le_mul_left _ hn)
  have hg' : rankGates m j c p*n ≤ 1200*q :=
    (Nat.mul_le_mul_right n hg).trans (by rw [mul_assoc]; exact Nat.mul_le_mul_left _ hn)
  have ha : evalCharge m L n ((m:ℝ)/2-((m-z)/2 : ℕ)) ≤ (2^67+16)*q*z := by
    have hx := gapScale (by omega : 1 ≤ m) hz hz' hgap
    have hq : q ≤ q*z := Nat.le_mul_of_pos_right _ hz
    unfold evalCharge
    unfold q at *
    rw [add_mul,add_mul]
    simp only [mul_assoc] at hx ⊢
    omega
  simp only [solveBudget,← hL,tailBudget]
  refine ⟨?_,?_,?_⟩
  · dsimp [p,c,q] at hw' hb hy
    linarith only [hw',hb,hy,Nat.zero_le (j*2^m)]
  · have hh := Nat.mul_le_mul_left j ha
    have hq := Nat.le_mul_of_pos_right (j*q) hz
    dsimp [p,c,q] at hg' hh hb hq hy
    linarith only [hg',hh,hb,hq,hy,Nat.zero_le (j*2^m*z)]
  · omega

end
end QLDPCEncoding.FastLine
