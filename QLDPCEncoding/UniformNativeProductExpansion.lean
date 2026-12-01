import QLDPCEncoding.NativeExpansionProbability
import QLDPCEncoding.UniformKernelProductExpansion

/-!
# Uniform simultaneous local expansion and endpoint rank

The relative expansion parameter is fixed before the degree is chosen.
The same local matrices work for every pair of walks with the chosen
inverse pairing, since the rank test depends only on that pairing.
-/

namespace QLDPCEncoding

noncomputable section

set_option maxHeartbeats 800000 in
/-- The actual simultaneous native expansion event has arbitrarily
small failure mass at sufficiently large degree. -/
theorem exists_uniform_nativeProductExpansion (eta : ℝ) (heta : 0 < eta) (hetaOne : eta ≤ 1) :
    ∃ rho : ℝ, 0 < rho ∧ ∀ zeta : ℝ, 0 < zeta → ∃ N : ℕ,
      ∀ (B C D : Type) [Fintype B] [Fintype C] [Fintype D], N ≤ Fintype.card (Bool × B) →
        Fintype.card C + Fintype.card D = Fintype.card (Bool × B) →
        eta * (Fintype.card (Bool × B) : ℝ) ≤ Fintype.card C →
        eta * (Fintype.card (Bool × B) : ℝ) ≤ Fintype.card D →
        finiteUniformMass (Matrix C (Bool × B) Bit × Matrix C (Bool × B) Bit)
          (fun p => ¬ NativeProductExpansionEvent rho p) ≤ zeta := by
  obtain ⟨rho, hrho, hKernel⟩ := exists_uniform_kernelProductExpansion eta heta hetaOne
  refine ⟨rho, hrho, ?_⟩
  intro zeta hzeta
  let delta := min (1 / 4) (zeta / 6)
  have hdelta : 0 < delta := lt_min (by norm_num) (by positivity)
  have hdQuarter : delta ≤ 1 / 4 := min_le_left _ _
  have hdZeta : delta ≤ zeta / 6 := min_le_right _ _
  obtain ⟨N, hN⟩ := hKernel delta hdelta
  obtain ⟨gap, hgap⟩ := exp_neg_linear_eventually_le (Real.log 2) delta (Real.log_pos (by norm_num)) hdelta
  have hPower : 1 / (2 : ℝ) ^ gap ≤ delta := by
    have he := hgap gap le_rfl
    rw [mul_comm (Real.log 2), Real.exp_neg, Real.exp_nat_mul, Real.exp_log (by norm_num)] at he
    simpa only [one_div] using he
  obtain ⟨M, hM⟩ := exists_nat_ge ((gap : ℝ) / eta)
  refine ⟨N + M, ?_⟩
  intro B C D _ _ _ hn hcomp hC hD
  let A := Bool × B
  have hnN : N ≤ Fintype.card A := (Nat.le_add_right _ _).trans hn
  have hnM : (M : ℝ) ≤ Fintype.card A := by
    exact_mod_cast (Nat.le_add_left M N).trans hn
  have hg : (gap : ℝ) ≤ eta * (Fintype.card A : ℝ) := by
    rw [mul_comm eta]
    exact (div_le_iff₀ heta).mp (hM.trans hnM)
  have hgC : gap ≤ Fintype.card C := by exact_mod_cast hg.trans hC
  have hgD : gap ≤ Fintype.card D := by exact_mod_cast hg.trans hD
  have hFailC := (finiteUniformMass_not_fullRowRank_le_of_gap (A := A) (C := C) gap
    ((Nat.add_le_add_left hgD _).trans_eq hcomp)).trans hPower
  have hFailD := (finiteUniformMass_not_fullRowRank_le_of_gap (A := A) (C := D) gap
    ((Nat.add_le_add_left hgC _).trans_eq ((Nat.add_comm _ _).trans hcomp))).trans hPower
  exact (finiteUniformMass_not_nativeProductExpansionEvent_le rho delta hcomp hdQuarter hFailC hFailD
    (hN A C D hnN hC hD) (hN A D C hnN hD hC)).trans (by linarith only [hdZeta])

private def identityPairedLabels (B : Type) : PairedLabels (Bool × B) (Multiplicative Bit) where
  generator := fun _ => 1
  inverse := Equiv.boolNot.prodCongr (Equiv.refl _)
  involutive := by rintro ⟨b, i⟩; cases b <;> rfl
  different := by
    rintro ⟨b, i⟩ h
    have he : (!b) = b := congrArg Prod.fst h
    cases b <;> contradiction
  generator_inverse := by intro _; simp

set_option maxHeartbeats 800000 in
/-- The manuscript's row count meets the target rate and admits a
single local choice with both endpoint ranks and both expansion tests. -/
theorem exists_uniform_localData_at_rate (R : ℝ) (hR : 0 < R) (hR1 : R < 1) :
    ∃ rho : ℝ, 0 < rho ∧ ∃ N : ℕ, ∀ (B : Type) [Fintype B], N ≤ Fintype.card (Bool × B) →
      let r := ⌊((1 - Real.sqrt (max R (1 / 4))) / 2) * (Fintype.card (Bool × B) : ℝ)⌋₊
      0 < r ∧ r + 3 ≤ Fintype.card B ∧
      R ≤ (1 - 2 * (r : ℝ) / Fintype.card (Bool × B)) ^ 2 ∧
      ∃ H J : Matrix (Fin r) (Bool × B) Bit,
        Function.Surjective (pairedMatrixSum H).mulVec ∧ Function.Surjective (pairedMatrixSum J).mulVec ∧
        NativeProductExpansionEvent rho (H, J) := by
  let R0 := max R (1 / 4)
  have hR0pos : 0 ≤ R0 := hR.le.trans (le_max_left _ _)
  have hR0one : R0 < 1 := max_lt_iff.mpr ⟨hR1, by norm_num⟩
  have hR0min : 1 / 4 ≤ R0 := le_max_right _ _
  let s := Real.sqrt R0
  have hs : 0 ≤ s := Real.sqrt_nonneg _
  have hsSq : s ^ 2 = R0 := Real.sq_sqrt hR0pos
  have hsOne : s < 1 := (Real.sqrt_lt' (by norm_num)).mpr (by linarith only [hR0one])
  have hsHalf : 1 / 2 ≤ s := by
    by_contra h
    have hlt : s < 1 / 2 := lt_of_not_ge h
    have hprod : 0 < (1 / 2 - s) * (1 / 2 + s) := mul_pos (sub_pos.mpr hlt) (by positivity)
    nlinarith only [hprod, hsSq, hR0min]
  let eta0 := (1 - s) / 2
  have he0 : 0 < eta0 := by change 0 < (1 - s) / 2; linarith only [hsOne]
  have heQuarter : eta0 ≤ 1 / 4 := by change (1 - s) / 2 ≤ 1 / 4; linarith only [hsHalf]
  let eta := eta0 / 2
  have he : 0 < eta := by positivity
  have heOne : eta ≤ 1 := by change eta0 / 2 ≤ 1; linarith only [heQuarter]
  obtain ⟨rho, hrho, hExp⟩ := exists_uniform_nativeProductExpansion eta he heOne
  obtain ⟨N, hN⟩ := hExp (1 / 2) (by norm_num)
  obtain ⟨M, hM⟩ := exists_nat_ge (1 / eta)
  refine ⟨rho, hrho, N + M + 12, ?_⟩
  intro B _ hn
  let n := Fintype.card (Bool × B)
  let x : ℝ := n
  change N + M + 12 ≤ n at hn
  let r := ⌊eta0 * x⌋₊
  dsimp only
  change 0 < r ∧ r + 3 ≤ Fintype.card B ∧ R ≤ (1 - 2 * (r : ℝ) / x) ^ 2 ∧
    ∃ H J : Matrix (Fin r) (Bool × B) Bit,
      Function.Surjective (pairedMatrixSum H).mulVec ∧ Function.Surjective (pairedMatrixSum J).mulVec ∧
      NativeProductExpansionEvent rho (H, J)
  have hx12 : 12 ≤ x := by
    change (12 : ℝ) ≤ (n : ℝ)
    exact_mod_cast (show 12 ≤ n by omega)
  have hx : 0 < x := by linarith only [hx12]
  have hxB : x = 2 * (Fintype.card B : ℝ) := by
    simp only [x, n, Fintype.card_prod, Fintype.card_bool, Nat.cast_mul, Nat.cast_ofNat]
  have heX : 1 ≤ eta * x := by
    have hMn : (M : ℝ) ≤ x := by
      change (M : ℝ) ≤ (n : ℝ)
      exact_mod_cast (show M ≤ n by omega)
    rw [mul_comm eta]
    exact (div_le_iff₀ he).mp (hM.trans hMn)
  have hrHi : (r : ℝ) ≤ eta0 * x := Nat.floor_le (mul_nonneg he0.le hx.le)
  have hrLo : eta * x ≤ (r : ℝ) := by
    have hf : eta0 * x < (r : ℝ) + 1 := Nat.lt_floor_add_one _
    change 1 ≤ eta0 / 2 * x at heX
    change eta0 / 2 * x ≤ (r : ℝ)
    linarith only [heX, hf]
  have hrPos : 0 < r := by
    have h : (0 : ℝ) < r := by linarith only [heX, hrLo]
    exact_mod_cast h
  have hrQuarter : (r : ℝ) ≤ (1 / 4) * x := hrHi.trans (mul_le_mul_of_nonneg_right heQuarter hx.le)
  have hrGap : r + 3 ≤ Fintype.card B := by
    have h : (r : ℝ) + 3 ≤ Fintype.card B := by linarith only [hx12, hxB, hrQuarter]
    exact_mod_cast h
  have hrN : r ≤ n := by
    have h : (r : ℝ) ≤ x := by linarith only [hrQuarter, hx12]
    change (r : ℝ) ≤ (n : ℝ) at h
    exact_mod_cast h
  have hrRate : R ≤ (1 - 2 * (r : ℝ) / x) ^ 2 := by
    have hfrac := (div_le_iff₀ hx).mpr hrHi
    have hbase : s ≤ 1 - 2 * (r : ℝ) / x := by
      change (r : ℝ) / x ≤ (1 - s) / 2 at hfrac
      rw [mul_div_assoc]
      linarith only [hfrac]
    calc
      R ≤ R0 := le_max_left _ _
      _ = s ^ 2 := hsSq.symm
      _ ≤ _ := pow_le_pow_left₀ hs hbase 2
  have hComplement : eta * x ≤ ((n - r : ℕ) : ℝ) := by
    rw [Nat.cast_sub hrN]
    have heighth : eta ≤ 1 / 8 := by change eta0 / 2 ≤ 1 / 8; linarith only [heQuarter]
    have hb := mul_le_mul_of_nonneg_right heighth hx.le
    change eta * x ≤ x - (r : ℝ)
    linarith only [hb, hrQuarter, hx12]
  have hcomp : Fintype.card (Fin r) + Fintype.card (Fin (n - r)) = n := by
    simp only [Fintype.card_fin]
    exact Nat.add_sub_of_le hrN
  have hm := hN B (Fin r) (Fin (n - r)) (show N ≤ n by omega) hcomp
    (by simpa only [Fintype.card_fin] using hrLo) (by simpa only [Fintype.card_fin] using hComplement)
  let L := identityPairedLabels B
  have hL (p : Bool × B) : L.inverse p = (!p.1, p.2) := rfl
  obtain ⟨H, J, hH, hJ, hGood⟩ := exists_paired_nativeLocalData L L hL hL rho
    (by simpa only [Fintype.card_fin] using hrGap) hm
  exact ⟨hrPos, hrGap, hrRate, H, J, (augmentedEndpointStack_surjective_iff_pairedSum L hL H).mp hH,
    (augmentedEndpointStack_surjective_iff_pairedSum L hL J).mp hJ, hGood⟩

end

end QLDPCEncoding
