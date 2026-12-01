import QLDPCEncoding.KernelProductFailure
import QLDPCEncoding.LocalHammingBall

/-!
# Uniform random product expansion for kernel codes

The two radius choices depend only on the lower bound on the row
fractions. The smaller of the resulting expansion constants works
for all sufficiently large lengths and any prescribed failure mass.
-/

namespace QLDPCEncoding

open QEC.Coding QEC.Coding.QuantumTanner

noncomputable section

private theorem exp_log_two_mul (k : ℕ) : Real.exp ((k : ℝ) * Real.log 2) = (2 : ℝ) ^ k := by
  rw [Real.exp_nat_mul, Real.exp_log (by norm_num)]

/-- An exponential with a strictly negative linear exponent is
uniformly below any positive bound at all sufficiently large lengths. -/
theorem exp_neg_linear_eventually_le (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → Real.exp (-(a * n)) ≤ b := by
  obtain ⟨N, hN⟩ := exists_nat_ge ((1 / b) / a)
  refine ⟨N, fun n hn => ?_⟩
  have hcast : (N : ℝ) ≤ n := by exact_mod_cast hn
  have hx : 1 / b ≤ a * n := by
    rw [mul_comm a]
    exact (div_le_iff₀ ha).mp (hN.trans hcast)
  have he : 1 / b ≤ Real.exp (a * n) :=
    hx.trans ((le_add_of_nonneg_right (by norm_num : (0 : ℝ) ≤ 1)).trans (Real.add_one_le_exp _))
  rw [Real.exp_neg, ← one_div]
  simpa only [one_div, inv_inv] using one_div_le_one_div_of_le (by positivity : 0 < 1 / b) he

variable {A C D : Type} [Fintype A] [Fintype C] [Fintype D]

private theorem rowFailure_bounds (eta : ℝ) (w k : ℕ)
    (hrows : 64 ≤ Fintype.card C) (hRate : eta * (Fintype.card A : ℝ) ≤ Fintype.card C)
    (hk : k ≤ Fintype.card C)
    (hBall : (Nat.card {x : Bits A // HammingWeight x ≤ w} : ℝ) ≤
      Real.exp ((eta * Real.log 2 / 64) * Fintype.card A)) :
    finiteUniformMass (Matrix C A Bit)
      (fun H => ¬ HasMinimumDistanceAtLeast (parityCheckKernelCode H.mulVecLin) (w + 1)) ≤
        Real.exp (-((eta * Real.log 2 / 64) * Fintype.card A)) ∧
    finiteUniformMass (Matrix C A Bit) (fun H => ¬ HasSparseIntersectionGap H.mulVecLin.ker w k) ≤
      2 * Real.exp (-((eta * Real.log 2 / 64) * Fintype.card A)) := by
  let r := Fintype.card C
  let b := r / 16
  let t : ℝ := (eta * Real.log 2 / 64) * Fintype.card A
  have hr : r ≤ 64 * b := by
    change 64 ≤ r at hrows
    change r ≤ 64 * (r / 16)
    omega
  have hr' : (r : ℝ) ≤ 64 * (b : ℝ) := by exact_mod_cast hr
  have hbase : eta * (Fintype.card A : ℝ) / 64 ≤ b := by
    change eta * (Fintype.card A : ℝ) ≤ (r : ℝ) at hRate
    linarith only [hRate, hr']
  have hExponent : t ≤ (b : ℝ) * Real.log 2 := by
    calc
      _ = (eta * (Fintype.card A : ℝ) / 64) * Real.log 2 := by simp only [t]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hbase (Real.log_nonneg (by norm_num))
  have hPow : Real.exp t ≤ (2 : ℝ) ^ b := by
    rw [← exp_log_two_mul]
    exact Real.exp_le_exp.mpr hExponent
  have hInv : 1 / (2 : ℝ) ^ b ≤ Real.exp (-t) := by
    rw [Real.exp_neg, ← one_div]
    exact one_div_le_one_div_of_le (Real.exp_pos _) hPow
  have hBall' : (Nat.card {x : Bits A // HammingWeight x ≤ w} : ℝ) ≤ (2 : ℝ) ^ b := hBall.trans hPow
  constructor
  · refine (finiteUniformMass_not_kernelDistance_le (C := C) (A := A) w).trans ?_
    calc
      _ ≤ (2 : ℝ) ^ b / (2 : ℝ) ^ r := div_le_div_of_nonneg_right hBall' (by positivity)
      _ ≤ 1 / (2 : ℝ) ^ b := by
        apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
        rw [one_mul, ← pow_add]
        apply pow_le_pow_right₀ (by norm_num)
        change r / 16 + r / 16 ≤ r
        omega
      _ ≤ _ := hInv
  · refine (finiteUniformMass_not_sparseIntersectionGap_le_geometric (C := C) (A := A) w k hk hrows hBall').trans ?_
    calc
      _ = 2 * (1 / (2 : ℝ) ^ b) := (mul_one_div _ _).symm
      _ ≤ _ := mul_le_mul_of_nonneg_left hInv (by norm_num)

private theorem light_rank_numerator_le {k n : ℕ} (hk : k ≤ n) (hn : 1 ≤ n) :
    (((k + 1 : ℕ) : ℝ) * 2 ^ n + 1) ≤ Real.exp (3 * (n : ℝ) * Real.log 2) := by
  have ha : (((k + 1 : ℕ) : ℝ)) ≤ (2 : ℝ) ^ n := by
    have hn' : n + 1 ≤ 2 ^ n := Nat.lt_two_pow_self
    exact_mod_cast (Nat.succ_le_succ hk).trans hn'
  have h2 : (1 : ℝ) ≤ 2 ^ n := by
    simpa only [pow_zero] using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (Nat.zero_le n)
  have hprod : (1 : ℝ) ≤ 2 ^ n * 2 ^ n := by
    simpa only [one_mul] using mul_le_mul h2 h2 (by norm_num : (0 : ℝ) ≤ 1) (by positivity)
  calc
    _ ≤ (2 : ℝ) ^ n * 2 ^ n + 1 := add_le_add (mul_le_mul_of_nonneg_right ha (by positivity)) le_rfl
    _ ≤ (2 : ℝ) ^ n * 2 ^ n + (2 : ℝ) ^ n * 2 ^ n := add_le_add le_rfl hprod
    _ = (2 : ℝ) ^ (n + n + 1) := by rw [pow_succ, pow_add]; ring
    _ ≤ (2 : ℝ) ^ (3 * n) := pow_le_pow_right₀ (by norm_num) (by omega)
    _ = _ := by rw [← exp_log_two_mul, Nat.cast_mul]; norm_num

private theorem lightRankFailure_bound (mu : ℝ) (W k : ℕ)
    (hC : 2 * k ≤ Fintype.card C) (hD : 2 * k ≤ Fintype.card D)
    (hk : k ≤ Fintype.card A) (hn : 1 ≤ Fintype.card A)
    (hBall : (Nat.card {x : Bits (A × A) // HammingWeight x ≤ W} : ℝ) ≤
      Real.exp (mu * (Fintype.card A : ℝ) ^ 2))
    (hSmall : 3 * (Fintype.card A : ℝ) * Real.log 2 ≤ mu * (Fintype.card A : ℝ) ^ 2)
    (hLarge : 3 * mu * (Fintype.card A : ℝ) ^ 2 ≤ (k : ℝ) ^ 2 * Real.log 2) :
    finiteUniformMass (Matrix C A Bit × Matrix D A Bit)
      (fun p => ¬ HasLightProductKernelRankBound p.1 p.2 W (2 * k)) ≤
        Real.exp (-(mu * (Fintype.card A : ℝ) ^ 2)) := by
  let t := mu * (Fintype.card A : ℝ) ^ 2
  let ball : ℝ := Nat.card {x : Bits (A × A) // HammingWeight x ≤ W}
  let num : ℝ := (((k + 1 : ℕ) : ℝ) * 2 ^ Fintype.card A + 1)
  have hnum : num ≤ Real.exp t := (light_rank_numerator_le hk hn).trans (Real.exp_le_exp.mpr hSmall)
  have hdenom : Real.exp (3 * t) ≤ (2 : ℝ) ^ (k * k) := by
    rw [← exp_log_two_mul]
    apply Real.exp_le_exp.mpr
    push_cast
    rw [show (((k : ℝ) * k) * Real.log 2) = (k : ℝ) ^ 2 * Real.log 2 by ring]
    change 3 * (mu * (Fintype.card A : ℝ) ^ 2) ≤ _
    linarith only [hLarge]
  refine (finiteUniformMass_not_lightProductKernelRankBound_le (A := A) (B := A) W k hC hD).trans ?_
  calc
    ball * num / (2 : ℝ) ^ (k * k) ≤ Real.exp t * Real.exp t / (2 : ℝ) ^ (k * k) := by
      apply div_le_div_of_nonneg_right _ (by positivity)
      exact mul_le_mul hBall hnum (by positivity) (by positivity)
    _ ≤ Real.exp t * Real.exp t / Real.exp (3 * t) :=
      div_le_div_of_nonneg_left (by positivity) (Real.exp_pos _) hdenom
    _ = _ := by
      rw [← Real.exp_add, ← Real.exp_sub]
      exact congrArg Real.exp (by simp only [t]; ring)

set_option maxHeartbeats 1000000 in
/-- Two independent uniform binary checks with row fractions at least
`eta` give kernel codes with a single positive relative expansion
parameter and a failure mass tending to zero. -/
theorem exists_uniform_kernelProductExpansion (eta : ℝ) (hEta : 0 < eta) (hEtaOne : eta ≤ 1) :
    ∃ rho : ℝ, 0 < rho ∧ ∀ zeta : ℝ, 0 < zeta → ∃ N : ℕ,
      ∀ (A C D : Type) [Fintype A] [Fintype C] [Fintype D], N ≤ Fintype.card A →
        eta * (Fintype.card A : ℝ) ≤ Fintype.card C → eta * (Fintype.card A : ℝ) ≤ Fintype.card D →
        finiteUniformMass (Matrix C A Bit × Matrix D A Bit)
          (fun p => ¬ Tanner.HasProductExpansion (parityCheckKernelCode p.1.mulVecLin)
            (parityCheckKernelCode p.2.mulVecLin) (rho * Fintype.card A)) ≤ zeta := by
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let lam : ℝ := eta * Real.log 2 / 64
  let mu : ℝ := eta ^ 2 * Real.log 2 / 256
  have hlam : 0 < lam := by positivity
  have hmu : 0 < mu := by positivity
  obtain ⟨alpha, ha, haOne, hBallWord⟩ := exists_pos_card_hammingBall_le_exp lam hlam
  obtain ⟨gamma, hg, _, hBallMatrix⟩ := exists_pos_card_hammingBall_le_exp mu hmu
  let theta := alpha / 8
  have ht : 0 < theta := by positivity
  have htOne : theta ≤ 1 := by change alpha / 8 ≤ 1; linarith only [haOne]
  have htSq : theta ^ 2 ≤ theta := by
    simpa only [pow_two, mul_one] using mul_le_mul_of_nonneg_left htOne ht.le
  let rho := min (theta ^ 2 / 4) (gamma / 4)
  have hrho : 0 < rho := lt_min (by positivity) (by positivity)
  have hrhoSq : 2 * rho ≤ theta ^ 2 := by
    have h := min_le_left (theta ^ 2 / 4) (gamma / 4)
    change rho ≤ theta ^ 2 / 4 at h
    linarith only [h, sq_nonneg theta]
  have hrhoGamma : 2 * rho ≤ gamma := by
    have h := min_le_right (theta ^ 2 / 4) (gamma / 4)
    change rho ≤ gamma / 4 at h
    linarith only [h, hg]
  refine ⟨rho, hrho, ?_⟩
  intro zeta hzeta
  let delta := zeta / 5
  have hdelta : 0 < delta := by positivity
  obtain ⟨nrow, hnrow⟩ := exists_nat_ge (64 / eta)
  obtain ⟨nnum, hnnum⟩ := exists_nat_ge (3 * Real.log 2 / mu)
  obtain ⟨nword, hword⟩ := exp_neg_linear_eventually_le lam (delta / 2) hlam (by positivity)
  obtain ⟨nmat, hmat⟩ := exp_neg_linear_eventually_le mu delta hmu hdelta
  refine ⟨1 + nrow + nnum + nword + nmat, ?_⟩
  intro A C D _ _ _ hn hRateC hRateD
  let n := Fintype.card A
  let x : ℝ := n
  change 1 + nrow + nnum + nword + nmat ≤ n at hn
  have hnOne : 1 ≤ n := by omega
  have hxOne : 1 ≤ x := by
    change (1 : ℝ) ≤ (n : ℝ)
    exact_mod_cast hnOne
  have hx : 0 ≤ x := by positivity
  have hEtaN : 64 ≤ eta * x := by
    have hn' : (nrow : ℝ) ≤ x := by
      change (nrow : ℝ) ≤ (n : ℝ)
      exact_mod_cast (show nrow ≤ n by omega)
    rw [mul_comm eta]
    exact (div_le_iff₀ hEta).mp (hnrow.trans hn')
  have hC : 64 ≤ Fintype.card C := by exact_mod_cast hEtaN.trans hRateC
  have hD : 64 ≤ Fintype.card D := by exact_mod_cast hEtaN.trans hRateD
  let k := ⌊eta * x / 4⌋₊
  have hkUpper : (k : ℝ) ≤ eta * x / 4 := Nat.floor_le (by positivity)
  have hkLower : eta * x / 8 ≤ (k : ℝ) := by
    have h := Nat.lt_floor_add_one (eta * x / 4)
    change eta * x / 4 < (k : ℝ) + 1 at h
    linarith only [h, hEtaN]
  have hkC : 2 * k ≤ Fintype.card C := by
    have h : 2 * (k : ℝ) ≤ Fintype.card C := by
      change eta * x ≤ (Fintype.card C : ℝ) at hRateC
      linarith only [hkUpper, hRateC, hEtaN]
    exact_mod_cast h
  have hkD : 2 * k ≤ Fintype.card D := by
    have h : 2 * (k : ℝ) ≤ Fintype.card D := by
      change eta * x ≤ (Fintype.card D : ℝ) at hRateD
      linarith only [hkUpper, hRateD, hEtaN]
    exact_mod_cast h
  have hkN : k ≤ n := by
    have h : (k : ℝ) ≤ x := by
      have hbound := mul_le_of_le_one_left hx hEtaOne
      linarith only [hkUpper, hbound, hx]
    change (k : ℝ) ≤ (n : ℝ) at h
    exact_mod_cast h
  have hSmall : 3 * x * Real.log 2 ≤ mu * x ^ 2 := by
    have hn' : (nnum : ℝ) ≤ x := by
      change (nnum : ℝ) ≤ (n : ℝ)
      exact_mod_cast (show nnum ≤ n by omega)
    have hnum : 3 * Real.log 2 ≤ x * mu := (div_le_iff₀ hmu).mp (hnnum.trans hn')
    calc
      _ = (3 * Real.log 2) * x := by ring
      _ ≤ (x * mu) * x := mul_le_mul_of_nonneg_right hnum hx
      _ = _ := by ring
  have hLarge : 3 * mu * x ^ 2 ≤ (k : ℝ) ^ 2 * Real.log 2 := by
    calc
      _ ≤ 4 * mu * x ^ 2 := by
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by norm_num) hmu.le) (sq_nonneg x)
      _ = (eta * x / 8) ^ 2 * Real.log 2 := by simp only [mu]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hkLower 2) hlog.le
  let w := ⌊theta * x⌋₊
  let lineWeight := rho * x
  let W := ⌊lineWeight * (x + x)⌋₊
  have hwUpper : (w : ℝ) ≤ theta * x := Nat.floor_le (by positivity)
  have hwLower : theta * x < (w : ℝ) + 1 := Nat.lt_floor_add_one _
  have hpos : 0 ≤ lineWeight := by positivity
  have hLines : 2 * lineWeight ≤ (w + 1 : ℕ) := by
    rw [Nat.cast_add, Nat.cast_one]
    calc
      _ = (2 * rho) * x := by simp only [lineWeight]; ring
      _ ≤ theta * x := mul_le_mul_of_nonneg_right (hrhoSq.trans htSq) hx
      _ ≤ _ := hwLower.le
  have hArea : lineWeight * (x + x) = (2 * rho) * x ^ 2 := by simp only [lineWeight]; ring
  have hPuncture : lineWeight * (x + x) ≤ ((w + 1) * (w + 1) : ℕ) := by
    push_cast
    calc
      _ = (2 * rho) * x ^ 2 := hArea
      _ ≤ theta ^ 2 * x ^ 2 := mul_le_mul_of_nonneg_right hrhoSq (by positivity)
      _ = (theta * x) * (theta * x) := by ring
      _ ≤ _ := mul_le_mul hwLower.le hwLower.le (by positivity) (by positivity)
  have hLight : lineWeight * (x + x) ≤ (W + 1 : ℕ) := by
    rw [Nat.cast_add, Nat.cast_one]
    exact (Nat.lt_floor_add_one _).le
  have hBall1 : (Nat.card {c : Bits A // HammingWeight c ≤ 2 * w} : ℝ) ≤ Real.exp (lam * x) := by
    apply hBallWord A (2 * w)
    push_cast
    change 2 * (w : ℝ) ≤ alpha * x
    change (w : ℝ) ≤ alpha / 8 * x at hwUpper
    have hp : 0 ≤ alpha * x := by positivity
    linarith only [hwUpper, hp]
  have hBall2 : (Nat.card {c : Bits (A × A) // HammingWeight c ≤ W} : ℝ) ≤ Real.exp (mu * x ^ 2) := by
    have hw : (W : ℝ) ≤ gamma * (Fintype.card (A × A) : ℝ) := by
      rw [Fintype.card_prod, Nat.cast_mul]
      calc
        _ ≤ lineWeight * (x + x) := Nat.floor_le (by positivity)
        _ = (2 * rho) * x ^ 2 := hArea
        _ ≤ gamma * x ^ 2 := mul_le_mul_of_nonneg_right hrhoGamma (by positivity)
        _ = _ := by change gamma * x ^ 2 = gamma * (x * x); ring
    simpa only [Fintype.card_prod, Nat.cast_mul, pow_two, n, x] using hBallMatrix (A × A) W hw
  obtain ⟨hDistanceC, hSparseC⟩ := rowFailure_bounds (C := C) eta (2 * w) (2 * k) hC hRateC hkC hBall1
  obtain ⟨hDistanceD, hSparseD⟩ := rowFailure_bounds (C := D) eta (2 * w) (2 * k) hD hRateD hkD hBall1
  have hDec1 : Real.exp (-(lam * x)) ≤ delta / 2 := hword n (by omega)
  have hDec2 : Real.exp (-(mu * x ^ 2)) ≤ delta := by
    have hxSq : x ≤ x ^ 2 := by simpa only [one_mul, pow_two] using mul_le_mul_of_nonneg_right hxOne hx
    refine (Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left hxSq hmu.le))).trans ?_
    exact hmat n (by omega)
  have hDelta : delta / 2 ≤ delta := by linarith only [hdelta]
  have hDoubled : 2 * Real.exp (-(lam * x)) ≤ delta := by linarith only [hDec1]
  have hRank := (lightRankFailure_bound (A := A) mu W k hkC hkD hkN hnOne hBall2 hSmall hLarge).trans hDec2
  refine (finiteUniformMass_not_kernelProductExpansion_le w W (2 * k) lineWeight delta hpos
    hLines hPuncture hLight (hDistanceC.trans (hDec1.trans hDelta)) (hDistanceD.trans (hDec1.trans hDelta))
    (hSparseC.trans hDoubled) (hSparseD.trans hDoubled) hRank).trans_eq ?_
  simp only [delta]
  ring

end

end QLDPCEncoding
