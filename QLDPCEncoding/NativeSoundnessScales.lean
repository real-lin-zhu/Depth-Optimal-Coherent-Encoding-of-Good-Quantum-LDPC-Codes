import QLDPCEncoding.NativeTannerSoundness
import QLDPCEncoding.SyndromeClustering

/-!
# Block-independent soundness and energy parameters
-/

namespace QLDPCEncoding.Tanner

open QEC.Coding

noncomputable section

def nativeRelativeSoundnessRadius (rho degree lam : ℝ) : ℝ :=
  rho * spectralMargin rho lam / (4 * degree * quadraticCoefficient rho degree)

def nativeSyndromeSoundnessFactor (rho degree lam : ℝ) : ℝ :=
  degree ^ 2 * (1 + 2 * (4 * rho + 8) / spectralMargin rho lam)

def nativeNormalizedEnergyThreshold (rho degree lam : ℝ) : ℝ :=
  nativeRelativeSoundnessRadius rho degree lam / (128 * (nativeSyndromeSoundnessFactor rho degree lam + 1))

theorem nativeSoundness_scales_positive {rho degree lam : ℝ} (hρ : 0 < rho) (hΔ : 0 < degree)
    (hγ : 0 < spectralMargin rho lam) :
    0 < nativeRelativeSoundnessRadius rho degree lam ∧ 0 < nativeSyndromeSoundnessFactor rho degree lam ∧
      0 < nativeNormalizedEnergyThreshold rho degree lam := by
  simp only [nativeNormalizedEnergyThreshold, nativeRelativeSoundnessRadius, nativeSyndromeSoundnessFactor, quadraticCoefficient]
  exact ⟨by positivity, by positivity, by positivity⟩

/-- Scaling the permitted number of check violations linearly in the
block size gives a fixed normalized energy threshold. -/
theorem nativeNormalizedEnergyThreshold_parameters {rho degree lam n : ℝ} (hρ : 0 < rho) (hΔ : 0 < degree)
    (hγ : 0 < spectralMargin rho lam) (hn : 0 < n) :
    let radius := nativeRelativeSoundnessRadius rho degree lam * n
    let C := nativeSyndromeSoundnessFactor rho degree lam
    let ε := radius / (4 * (C + 1))
    0 < ε ∧ 0 ≤ C ∧ 4 * C * ε ≤ radius ∧ ε / (32 * n) = nativeNormalizedEnergyThreshold rho degree lam := by
  let a := nativeRelativeSoundnessRadius rho degree lam
  let C := nativeSyndromeSoundnessFactor rho degree lam
  obtain ⟨ha, hC, _⟩ := nativeSoundness_scales_positive hρ hΔ hγ
  have hC' : 0 < C + 1 := by
    change 0 < nativeSyndromeSoundnessFactor rho degree lam + 1
    positivity
  change 0 < a * n / (4 * (C + 1)) ∧ 0 ≤ C ∧
    4 * C * (a * n / (4 * (C + 1))) ≤ a * n ∧
    (a * n / (4 * (C + 1))) / (32 * n) = a / (128 * (C + 1))
  refine ⟨by positivity, hC.le, ?_, ?_⟩
  · have hden : 0 < 4 * (C + 1) := by positivity
    rw [← mul_div_assoc]
    apply (div_le_iff₀ hden).mpr
    calc
      4 * C * (a * n) ≤ (4 * (C + 1)) * (a * n) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by norm_num)) (by norm_num)) (by positivity)
      _ = _ := mul_comm _ _
  · field_simp [hC'.ne', hn.ne']; ring

variable {A C E F G : Type} [Group G] [Fintype G] [DecidableEq G] [Fintype A] [DecidableEq A] [Nonempty A]
  [Fintype C] [Fintype E] [Fintype F]
  (L R : PairedLabels A G) (H J : Matrix C A Bit)
  (KA : Module.Basis E Bit (LinearMap.ker H.mulVecLin)) (KB : Module.Basis F Bit (LinearMap.ker J.mulVecLin))

/-- Both native soundness estimates have a linear radius and one
coefficient fixed by the local data and the walk bounds. -/
theorem native_smallWeightSoundness_relative {rho lam : ℝ}
    (hρ : 0 < rho) (hlam : 0 ≤ lam) (hγ : 0 < spectralMargin rho lam)
    (hL : WalkNormBound (leftSteps L) lam) (hR : WalkNormBound (rightSteps R) lam)
    (he : HasProductExpansion (parityCheckRowCode H.mulVecLin) (parityCheckKernelCode J.mulVecLin) (rho * Fintype.card A))
    (heDual : HasProductExpansion (parityCheckKernelCode H.mulVecLin) (parityCheckRowCode J.mulVecLin) (rho * Fintype.card A)) :
    let P := nativeZChecks L R H J KA
    let Q := nativeXChecks L R H J KB
    let n : ℝ := Fintype.card (Face A A G)
    let radius := nativeRelativeSoundnessRadius rho (Fintype.card A) lam * n
    let C := nativeSyndromeSoundnessFactor rho (Fintype.card A) lam
    SmallWeightSoundness P (parityCheckRowCode Q).carrier radius C ∧
      SmallWeightSoundness Q (parityCheckRowCode P).carrier radius C := by
  have hn : (Fintype.card (Face A A G) : ℝ) = (Fintype.card A : ℝ) ^ 2 * Fintype.card G := by
    simp only [Face, Fintype.card_prod, Nat.cast_mul, pow_two, mul_assoc]
  constructor
  · intro e hw
    exact nativeX_smallError_soundness L R H J KA KB e rfl hρ hlam hL hR he hγ
      (by simpa only [hn, nativeRelativeSoundnessRadius] using hw)
  · intro e hw
    exact nativeZ_smallError_soundness L R H J KA KB e rfl hρ hlam hL hR heDual hγ
      (by simpa only [hn, nativeRelativeSoundnessRadius] using hw)

omit [Group G] [DecidableEq G] [DecidableEq A] [Nonempty A] in
include KA KB in
/-- Each syndrome sector has at most one bit per face. -/
theorem native_sector_card_le_faces (hRanks : 2 * Fintype.card C ≤ Fintype.card A) :
    Fintype.card (Bool × Face E C G) ≤ Fintype.card (Face A A G) ∧
      Fintype.card (Bool × Face C F G) ≤ Fintype.card (Face A A G) := by
  have hA : Fintype.card E ≤ Fintype.card A := by
    rw [← Module.finrank_eq_card_basis KA]
    exact (Submodule.finrank_le _).trans_eq (by simp)
  have hB : Fintype.card F ≤ Fintype.card A := by
    rw [← Module.finrank_eq_card_basis KB]
    exact (Submodule.finrank_le _).trans_eq (by simp)
  simp only [Face, Fintype.card_prod, Fintype.card_bool]
  constructor
  · calc
      _ = (Fintype.card E * (2 * Fintype.card C)) * Fintype.card G := by ring
      _ ≤ (Fintype.card A * Fintype.card A) * Fintype.card G := Nat.mul_le_mul_right _ (Nat.mul_le_mul hA hRanks)
      _ = _ := Nat.mul_assoc _ _ _
  · calc
      _ = ((2 * Fintype.card C) * Fintype.card F) * Fintype.card G := by ring
      _ ≤ (Fintype.card A * Fintype.card A) * Fintype.card G := Nat.mul_le_mul_right _ (Nat.mul_le_mul hRanks hB)
      _ = _ := Nat.mul_assoc _ _ _

end

end QLDPCEncoding.Tanner
