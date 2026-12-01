import QLDPCEncoding.CSSMeasurementSpread
import QLDPCEncoding.NativeThermalTrace

/-!
# Normalized check energy implies separated measurement events

The normalized energy is the average of the expected violation
fractions measured in the two product bases. A Markov bound gives
the small discarded mass required by the cluster argument.
-/

namespace QLDPCEncoding

open QEC.Coding QEC.Coding.CSSGibbs QEC.Coding.PauliSymplectic QEC.Semantics

noncomputable section

variable {I κZ κX : Type} [Fintype I] [DecidableEq I]
  [Fintype κZ] [Fintype κX] [DecidableEq κZ] [DecidableEq κX]
variable (P : Bits I →ₗ[Bit] Bits κZ) (Q : Bits I →ₗ[Bit] Bits κX)
variable (horth : ∀ p q, wordPairing (parityCheckRow P p) (parityCheckRow Q q) = 0)

local notation "Reg" => Qubit.QubitRegister I
local notation "bZ" => EuclideanSpace.basisFun (Word (ZMod 2) I) ℂ
local notation "bX" => binaryFourierBasis (I := I)
local notation "checks" => binaryCSSParityCheckGenerators P Q
local notation "SX" => LinearCode.carrier (parityCheckRowCode (ι := I) Q)
local notation "SZ" => LinearCode.carrier (parityCheckRowCode (ι := I) P)

private theorem checkPenalty_eigenvalue (a : κZ ⊕ κX) (v : Reg) (b : Bit)
    (h : toQubitOperator (checks a) v = binaryPhaseScalar b • v) :
    nativeCheckPenalty P Q a v = (if b = 0 then (0 : ℂ) else 1) • v := by
  have hs : v - binaryPhaseScalar b • v = (1 - binaryPhaseScalar b) • v := by
    rw [sub_smul, one_smul]
  rw [nativeCheckPenalty, LinearMap.smul_apply, LinearMap.sub_apply, Module.End.one_apply, h, hs, smul_smul]
  by_cases hb : b = 0
  · simp [hb]
  · norm_num [binaryPhaseScalar, hb]

private theorem expected_violation_count {K : Type} [Fintype K] (pick : K → κZ ⊕ κX)
    (b : OrthonormalBasis (Bits I) ℂ Reg) (syndrome : Bits I → Bits K) (ρ : DensityOperator Reg)
    (h : ∀ k w, toQubitOperator (checks (pick k)) (b w) = binaryPhaseScalar (syndrome w k) • b w) :
    realExpectation ρ (∑ k, nativeCheckPenalty P Q (pick k)) =
      ∑ w, (HammingWeight (syndrome w) : ℝ) * basisBornProbability b ρ w := by
  apply realExpectation_of_basis_eigenvalues
  intro w
  simp only [LinearMap.sum_apply, fun k => checkPenalty_eigenvalue P Q (pick k) (b w) (syndrome w k) (h k w),
    ← Finset.sum_smul]
  have hw : (HammingWeight (syndrome w) : ℂ) = ∑ k, if syndrome w k = 0 then 0 else 1 := by
    simp only [HammingWeight, hammingSupport, Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one,
      Nat.cast_zero, ite_not]
  rw [Complex.ofReal_natCast, hw]

/-- The physical normalized energy gives the two expected Hamming
weights of the measured classical syndromes. -/
theorem css_normalized_energy_eq_measurements (ρ : DensityOperator Reg) :
    realExpectation ρ (nativeHamiltonian P Q (checkSectorGap 1)) =
      (∑ w, (HammingWeight (P w) : ℝ) * basisBornProbability bZ ρ w) / (2 * Fintype.card κZ) +
      (∑ w, (HammingWeight (Q w) : ℝ) * basisBornProbability bX ρ w) / (2 * Fintype.card κX) := by
  let EZ : Operator Reg := ∑ p : κZ, nativeCheckPenalty P Q (.inl p)
  let EX : Operator Reg := ∑ q : κX, nativeCheckPenalty P Q (.inr q)
  have hz : realExpectation ρ EZ = ∑ w, (HammingWeight (P w) : ℝ) * basisBornProbability bZ ρ w :=
    expected_violation_count P Q Sum.inl bZ P ρ (by
      intro k w
      let v : Reg := bZ w
      change toQubitOperator (cssZCheck (parityCheckRow P k)) v = binaryPhaseScalar (P w k) • v
      rw [← parityCheckRow_wordPairing P k w]
      with_unfolding_all exact cssZCheck_apply_basis (parityCheckRow P k) w)
  have hx : realExpectation ρ EX = ∑ w, (HammingWeight (Q w) : ℝ) * basisBornProbability bX ρ w :=
    expected_violation_count P Q Sum.inr bX Q ρ (by
      intro k w
      simpa only [binaryCSSParityCheckGenerators, parityCheckRow_wordPairing] using
        cssXCheck_apply_binaryFourierBasis (parityCheckRow Q k) w)
  have hH : nativeHamiltonian P Q (checkSectorGap 1) =
      ((1 / (2 * Fintype.card κZ) : ℝ) : ℂ) • EZ +
      ((1 / (2 * Fintype.card κX) : ℝ) : ℂ) • EX := by
    rw [nativeHamiltonian_eq_penalty_sum, Fintype.sum_sum_type]
    simp only [checkSectorGap, Sum.elim_inl, Sum.elim_inr, ← Finset.smul_sum, EZ, EX]
  rw [hH, ← hz, ← hx]
  simp only [realExpectation, add_mul, smul_mul_assoc, map_add, map_smul, Complex.add_re,
    smul_eq_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  ring

private theorem markov_of_expected_violation_count {K : Type} [Fintype K]
    (b : OrthonormalBasis (Bits I) ℂ Reg) (ρ : DensityOperator Reg) (syndrome : Bits I → Bits K)
    (ε : ℝ) (hε : 0 < ε)
    (h : (∑ w, (HammingWeight (syndrome w) : ℝ) * basisBornProbability b ρ w) ≤ ε / 16) :
    (∑ w ∈ Finset.univ.filter (fun w : Bits I => ε < HammingWeight (syndrome w)), basisBornProbability b ρ w) ≤ 1 / 16 := by
  have hw : ε * (∑ w ∈ Finset.univ.filter (fun w : Bits I => ε < HammingWeight (syndrome w)), basisBornProbability b ρ w) ≤
      ∑ w, (HammingWeight (syndrome w) : ℝ) * basisBornProbability b ρ w := by
    rw [Finset.mul_sum, Finset.sum_filter]
    apply Finset.sum_le_sum
    intro w _
    split
    · rename_i hi
      exact mul_le_mul_of_nonneg_right hi.le (basisBornProbability_nonneg b ρ w)
    · exact mul_nonneg (Nat.cast_nonneg _) (basisBornProbability_nonneg b ρ w)
  apply le_of_mul_le_mul_left _ hε
  exact (hw.trans h).trans_eq (by ring)

include horth in
/-- Every mixed state below the normalized energy cutoff has separated
Born events in its computational or binary Fourier measurement. -/
theorem css_lowEnergy_measurement_spread [Nonempty κZ] [Nonempty κX]
    (x z : Bits I) (hx : P x = 0) (hz : Q z = 0) (hpair : wordPairing x z = 1)
    {radius C ε n : ℝ} (hP : SmallWeightSoundness P SX radius C) (hQ : SmallWeightSoundness Q SZ radius C)
    (hC : 0 ≤ C) (hε : 0 < ε) (hr : 4 * C * ε ≤ radius)
    (hnZ : (Fintype.card κZ : ℝ) ≤ n) (hnX : (Fintype.card κX : ℝ) ≤ n) (ρ : DensityOperator Reg)
    (henergy : realExpectation ρ (nativeHamiltonian P Q (checkSectorGap 1)) ≤ ε / (32 * n)) :
    hasSeparatedBornEvents (basisBornProbability bZ ρ) radius ∨
      hasSeparatedBornEvents (basisBornProbability bX ρ) radius := by
  have hpZ : 0 < (Fintype.card κZ : ℝ) := by exact_mod_cast Fintype.card_pos
  have hpX : 0 < (Fintype.card κX : ℝ) := by exact_mod_cast Fintype.card_pos
  have hn : 0 < n := hpZ.trans_le hnZ
  let zCost := ∑ w, (HammingWeight (P w) : ℝ) * basisBornProbability bZ ρ w
  let xCost := ∑ w, (HammingWeight (Q w) : ℝ) * basisBornProbability bX ρ w
  have hZ : 0 ≤ zCost := Finset.sum_nonneg fun w _ => mul_nonneg (Nat.cast_nonneg _) (basisBornProbability_nonneg bZ ρ w)
  have hX : 0 ≤ xCost := Finset.sum_nonneg fun w _ => mul_nonneg (Nat.cast_nonneg _) (basisBornProbability_nonneg bX ρ w)
  have hlim := (css_normalized_energy_eq_measurements P Q ρ).symm.le.trans henergy
  change zCost / (2 * Fintype.card κZ) + xCost / (2 * Fintype.card κX) ≤ ε / (32 * n) at hlim
  have hbound (W m : ℝ) (hm : 0 < m) (hmn : m ≤ n) (hl : W / (2 * m) ≤ ε / (32 * n)) : W ≤ ε / 16 := by
    calc
      _ ≤ (ε / (32 * n)) * (2 * m) := (div_le_iff₀ (by positivity)).mp hl
      _ ≤ (ε / (32 * n)) * (2 * n) := by gcongr
      _ = _ := by field_simp <;> norm_num
  exact css_lowSyndrome_measurement_spread P Q horth x z hx hz hpair hP hQ hC hε.le hr ρ
    (markov_of_expected_violation_count bZ ρ P ε hε
      (hbound zCost _ hpZ hnZ ((le_add_of_nonneg_right (div_nonneg hX (by positivity))).trans hlim)))
    (markov_of_expected_violation_count bX ρ Q ε hε
      (hbound xCost _ hpX hnX ((le_add_of_nonneg_left (div_nonneg hZ (by positivity))).trans hlim)))

end

end QLDPCEncoding
