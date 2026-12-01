import QLDPCEncoding.NativeColdGibbsDepth
import QLDPCEncoding.NativeGibbsFamily
import QLDPCEncoding.NativePauliStorage
import QLDPCEncoding.PauliWindowScales

/-!
# Preparation and thermalization on the same native family
-/

namespace QLDPCEncoding

open QEC.Coding Tanner Filter
open scoped NNReal

noncomputable section

set_option synthInstance.maxSize 16384
set_option synthInstance.maxHeartbeats 250000

section Family

variable {I : Type} [Fintype I] [Nonempty I]
  (H : ℕ → Type) [∀ t, Group (H t)] [seedFintype : ∀ t, Fintype (H t)]

/-- On the encoder family, one temperature threshold and one storage
exponent apply at every sufficiently large size. The same checks have
the controlled preparation upper and lower bounds. -/
def HasNativePassiveStorageFamily (s : ∀ t, I → H t) (rate : ℝ) (Γ : ℝ≥0) (hΓ : 0 < Γ) : Prop :=
  ∃ (k₀ : ℕ) (P : Bits (AmplifiedSeedLabel I k₀) →ₗ[Bit] Bits (AmplifiedSeedCheck I k₀)) (k₁ m r : ℕ),
    let A := Bool × ExtensionPairIndex I k₀ k₁ m
    let _ : DecidableEq A := Classical.decEq _
    ∃ (F J : Matrix (Fin r) A Bit) (distance rho lam a β₀ c : ℝ) (n₀ : ℕ),
      0 < distance ∧ 0 < a ∧ a < 1 ∧ a < nativeRelativeSoundnessRadius rho (Fintype.card A) lam ∧
        a < distance / 2 ∧ 0 ≤ β₀ ∧ 0 < c ∧ ∀ t : ℕ,
        let s₀ := (pairedPowerLabels (s t) k₀ 95).generator
        let G := CayleyEdgeExtension s₀ P
        let _ : Fintype G := cayleyEdgeExtensionFintype s₀ P
        let _ : DecidableEq G := Classical.decEq _
        let L := pairedPowerLabels (cayleyExtensionLazyGenerator s₀ P) k₁ m
        let KA := Module.finBasis Bit F.mulVecLin.ker
        let KB := Module.finBasis Bit J.mulVecLin.ker
        let n := Fintype.card (Face A A G)
        @Fintype.card (H t) (seedFintype t) ≤ n ∧
          HasGoodLogarithmicNativeCode L L F J KA KB rate distance ∧ HasNativeEncodingGibbsCircuits L L F J KA KB ∧
          (n₀ ≤ n → ∀ β ≥ β₀,
            HasNativePauliStorageWindow L L F J KA KB Γ hΓ a β c ∧ HasNativeColdGibbsDepthLowerBound L L F J KA KB β)

set_option maxHeartbeats 2800000 in
theorem exists_nativePassiveStorageFamily_of_seeds
    (s : ∀ t, I → H t) (inv : Equiv.Perm I)
    (hinv : ∀ t i, s t (inv i) = (s t i)⁻¹) (hG : ∀ t, IsPGroup 2 (H t))
    {seedNorm : ℝ} (hseed0 : 0 ≤ seedNorm) (hseed1 : seedNorm < 1)
    (hseed : ∀ t, WalkNormBound (fun i => Equiv.mulRight (s t i)) seedNorm)
    (rate : ℝ) (hRate0 : 0 < rate) (hRate1 : rate < 1) (Γ : ℝ≥0) (hΓ : 0 < Γ) :
    HasNativePassiveStorageFamily H s rate Γ hΓ := by
  classical
  obtain ⟨k₀, P, k₁, m, r, F, J, rho, lam, hRows, hdim, hRate, hRho, hLam, hGap, _, hExp, hFam⟩ :=
    exists_uniform_nativeLocalFamily_of_seeds H s inv hinv hG hseed0 hseed1 hseed rate hRate0 hRate1
  let A := Bool × ExtensionPairIndex I k₀ k₁ m
  let : DecidableEq A := Classical.decEq _
  let KA := Module.finBasis Bit F.mulVecLin.ker
  let KB := Module.finBasis Bit J.mulVecLin.ker
  let distance := relativeDistanceBound rho (Fintype.card A) lam
  let α := nativeRelativeSoundnessRadius rho (Fintype.card A) lam
  let K := nativeSyndromeSoundnessFactor rho (Fintype.card A) lam
  let ε := nativeNormalizedEnergyThreshold rho (Fintype.card A) lam
  have hDegree : (0 : ℝ) < Fintype.card A := by exact_mod_cast Fintype.card_pos
  have hMargin : 0 < spectralMargin rho lam := by
    unfold spectralMargin
    rw [mul_comm]
    exact sub_pos.mpr ((lt_div_iff₀ (by positivity : 0 < rho + 4)).mp hGap)
  obtain ⟨hα, hK, hε⟩ := nativeSoundness_scales_positive hRho hDegree hMargin
  have hDistance : 0 < distance := by
    change 0 < relativeDistanceBound rho (Fintype.card A) lam
    unfold relativeDistanceBound quadraticCoefficient
    positivity
  let a : ℝ := min (1 / 2) (min (α / 2) (distance / 4))
  have ha : 0 < a := lt_min (by norm_num) (lt_min (half_pos hα) (by positivity))
  have ha₁ : a < 1 := (min_le_left _ _).trans_lt (by norm_num)
  have haα : a < α := ((min_le_right _ _).trans (min_le_left _ _)).trans_lt (by linarith only [hα])
  have haδ : a < distance / 2 := ((min_le_right _ _).trans (min_le_right _ _)).trans_lt (by linarith only [hDistance])
  obtain ⟨βprep, _, hPrep⟩ := exists_nativeThermalThreshold ε 0 hε
  let κ : ℝ := 1 / 2 / K
  have hκ : 0 < κ := div_pos (by norm_num) hK
  obtain ⟨β₀, c, hβ₀, hPrep₀, hc, hExit⟩ := exists_uniform_pauliWindow_temperature Γ κ a βprep Γ.coe_nonneg hκ ha ha₁
  have hLarge : ∀ᶠ n : ℕ in atTop, (64 / α ^ 2) ^ 2 ≤ (n : ℝ) := by
    filter_upwards [eventually_ge_atTop (⌈(64 / α ^ 2) ^ 2⌉₊ : ℕ)] with n hn
    exact (Nat.le_ceil _).trans (by exact_mod_cast hn)
  obtain ⟨n₀, hN⟩ := eventually_atTop.mp ((pauliFloorRadius_eventually ha ha₁ haα haδ).and (hExit.and hLarge))
  refine ⟨k₀, P, k₁, m, r, F, J, distance, rho, lam, a, β₀, c, n₀,
    hDistance, ha, ha₁, haα, haδ, hβ₀, hc, fun t => ?_⟩
  let s₀ := (pairedPowerLabels (s t) k₀ 95).generator
  let G := CayleyEdgeExtension s₀ P
  let : Fintype G := cayleyEdgeExtensionFintype s₀ P
  let : DecidableEq G := Classical.decEq _
  let L := pairedPowerLabels (cayleyExtensionLazyGenerator s₀ P) k₁ m
  let V := cayleyEdgeKernel s₀ P
  let n := Fintype.card (Face A A G)
  obtain ⟨hV, hTwo, hSize, hIndex, hF, hJ, hRight, hLeft⟩ := hFam t
  have hb : 2 * Fintype.card (Fin r) < Fintype.card A := by simpa only [Fintype.card_fin] using hdim
  have hr : rate ≤ (1 - 2 * (Fintype.card (Fin r) : ℝ) / Fintype.card A) ^ 2 := by
    simpa only [Fintype.card_fin] using hRate
  have hGood := good_logarithmic_nativeCode L L F J KA KB hTwo V hV hIndex hF hJ hb hr hRho hLam hGap hLeft hRight hExp.1 hExp.2
  obtain ⟨_, _, _, _, ⟨d, hd, hdLower⟩, _⟩ := hGood.2
  have hgn : Fintype.card G ≤ n := by
    simp only [n, Fintype.card_prod, ← Nat.mul_assoc]
    exact Nat.le_mul_of_pos_left _ (Nat.mul_pos Fintype.card_pos Fintype.card_pos)
  refine ⟨hSize.trans (Nat.card_eq_fintype_card.le.trans hgn), hGood.2,
    nativeEncodingGibbsCircuits_of_rank L L F J KA KB hTwo V hV hIndex hF hJ, fun hn β hβ => ?_⟩
  obtain ⟨⟨hr₀, hrn, hrα, hrd⟩, hExponent, hBig⟩ := hN n hn
  have hk : 2 * (⌊a * (n : ℝ)⌋₊ - 1) < d := by exact_mod_cast hrd.trans_le hdLower
  have hβpos : 0 ≤ β := hβ₀.trans hβ
  have hCold : violationProbability (β / 2) < ε := by
    have hh := hPrep β (hPrep₀.trans hβ) 1 1 1 (by norm_num) le_rfl (by norm_num) le_rfl
    simp only [mul_one, add_zero] at hh
    linarith only [hh]
  obtain ⟨X⟩ := exists_nativeNormalization L L F J hTwo hF hJ
  have hSound := native_smallWeightSoundness_relative L L F J KA KB hRho hLam hMargin hLeft hRight hExp.1 hExp.2
  refine ⟨nativePauliStorageWindow_of_confinement L L F J KA KB X (by simpa) hb hd α K hK
    hSound.1 hSound.2 Γ hΓ a β c hβpos hr₀ hrn hrα hk (hExponent β hβ), ?_⟩
  have hDepth := native_preparationDepthLowerBounds L L F J KA KB hTwo hF hJ (by simpa) hb hd hRho hLam hMargin
    hLeft hRight hExp.1 hExp.2
  exact nativeColdGibbsDepthLowerBound_of_energy L L F J KA KB hDepth hα hBig hβpos hCold

end Family

namespace CongruenceSeed

theorem slThree_exists_nativePassiveStorageFamily (rate : ℝ) (hRate0 : 0 < rate) (hRate1 : rate < 1)
    (Γ : ℝ≥0) (hΓ : 0 < Γ) : HasNativePassiveStorageFamily (Group (Fin 3)) slThreeLazyGenerator rate Γ hΓ := by
  obtain ⟨lam, h0, h1, hgap⟩ := slThree_uniform_walkNorm
  exact exists_nativePassiveStorageFamily_of_seeds (Group (Fin 3)) slThreeLazyGenerator slThreeLazyInverseLabel
    slThreeLazyGenerator_inverse (isPGroup_fin_succ 2) h0 h1 hgap rate hRate0 hRate1 Γ hΓ

end CongruenceSeed

end

end QLDPCEncoding
