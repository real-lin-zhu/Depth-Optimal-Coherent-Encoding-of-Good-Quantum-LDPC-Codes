import QLDPCEncoding.CSSBoundedArityPreparationDepth
import QLDPCEncoding.CSSCoordinateReindex
import QLDPCEncoding.NativeSoundnessScales
import QLDPCEncoding.NativeTannerDistance
import QLDPCEncoding.NativeThermal
import QLDPCEncoding.ProductInputMixture

/-!
# Depth lower bounds for the physical native Hamiltonian
-/

namespace QLDPCEncoding

open QEC.Coding QEC.Coding.CSSGibbs QEC.Coding.PauliSymplectic QEC.Coding.StabilizerCode QEC.Semantics Tanner

noncomputable section

variable {A C E F G : Type} [Group G] [Nonempty A]
  [Fintype A] [Fintype C] [Fintype E] [Fintype F] [Fintype G]
  [DecidableEq A] [DecidableEq C] [DecidableEq E] [DecidableEq F] [DecidableEq G]
  (L R : PairedLabels A G) (H J : Matrix C A Bit)
  (KA : Module.Basis E Bit (LinearMap.ker H.mulVecLin)) (KB : Module.Basis F Bit (LinearMap.ker J.mulVecLin))

local notation "ZChecks" => nativeZChecks L R H J KA
local notation "XChecks" => nativeXChecks L R H J KB
local notation "ZLabels" => Bool × Face E C G
local notation "XLabels" => Bool × Face C F G

/-- The block size, soundness radius and normalized energy cutoff are
independent of the choice of auxiliary circuit wires and their labels. -/
def HasNativePreparationDepthLowerBounds (rho lam : ℝ) : Prop :=
  ∃ (hZ : Function.Surjective ZChecks) (hX : Function.Surjective XChecks),
    let n := Fintype.card (Face A A G)
    let a := nativeRelativeSoundnessRadius rho (Fintype.card A) lam
    let ε := nativeNormalizedEnergyThreshold rho (Fintype.card A) lam
    0 < Fintype.card ZLabels ∧ Fintype.card ZLabels ≤ n ∧
      0 < Fintype.card XLabels ∧ Fintype.card XLabels ≤ n ∧
      ∀ (I : Type) [Fintype I] [DecidableEq I] (S : FiniteSubsystem I)
        (e : S.SelectedCoordinates ≃ Face A A G) (ρ : DensityOperator (Qubit.QubitRegister I)),
        IsIndependentQubitInput ρ → ∀
        (arity : ℕ), 1 ≤ arity → ∀ layers : List (BoundedArityQubitLayer I arity),
      let P := reindexCSSCheck e ZChecks
      let Q := reindexCSSCheck e XChecks
      let horth := reindexCSSChecks_orthogonal e ZChecks XChecks (nativeChecks_orthogonal L R H J KA KB)
      let out := (boundedArityCircuitOutputChannel layers S).mapDensity ρ
      let lowerBound := Real.log (a ^ 2 * (n : ℝ) / 64) ≤ 3 * (layers.length : ℝ) * Real.log arity
      (realExpectation out (nativeHamiltonian P Q (checkSectorGap 1)) ≤ ε → lowerBound) ∧
        ∀ β η : ℝ,
          (violationProbability (β * n / (2 * Fintype.card ZLabels)) +
            violationProbability (β * n / (2 * Fintype.card XLabels))) / 2 + η < ε →
          physicalTraceDistance out (nativeGibbs P Q horth (reindexCSSCheck_surjective e ZChecks hZ)
            (reindexCSSCheck_surjective e XChecks hX) (checkSectorGap n) β) ≤ η → lowerBound

set_option synthInstance.maxSize 16384 in
set_option maxHeartbeats 2000000 in
theorem native_preparationDepthLowerBounds (hG : IsPGroup 2 G)
    (hH : Function.Surjective (augmentedEndpointStack L H).mulVec)
    (hJ : Function.Surjective (augmentedEndpointStack R J).mulVec)
    (hRows : 0 < Fintype.card C) (hRank : 2 * Fintype.card C < Fintype.card A)
    {d : ℕ}
    (hd : SemanticStabilizerDistance
      (binaryCSSSourceValidStabilizerOfParityChecks ZChecks XChecks (nativeChecks_orthogonal L R H J KA KB)) d)
    {rho lam : ℝ} (hρ : 0 < rho) (hlam : 0 ≤ lam) (hγ : 0 < spectralMargin rho lam)
    (hL : WalkNormBound (leftSteps L) lam) (hR : WalkNormBound (rightSteps R) lam)
    (he : HasProductExpansion (parityCheckRowCode H.mulVecLin) (parityCheckKernelCode J.mulVecLin) (rho * Fintype.card A))
    (heDual : HasProductExpansion (parityCheckKernelCode H.mulVecLin) (parityCheckRowCode J.mulVecLin) (rho * Fintype.card A)) :
    HasNativePreparationDepthLowerBounds L R H J KA KB rho lam := by
  obtain ⟨N⟩ := exists_nativeNormalization L R H J hG hH hJ
  have hFree : 0 < Fintype.card A - Fintype.card C := by omega
  let : Nonempty ZLabels := Fintype.card_pos_iff.mp (by
    rw [N.nativeZChecks_card KA]
    positivity)
  let : Nonempty XLabels := Fintype.card_pos_iff.mp (by
    rw [N.nativeXChecks_card KB]
    positivity)
  obtain ⟨x, z, hx, hz, hp⟩ := exists_css_logical_pair_of_semanticDistance ZChecks XChecks
    (nativeChecks_orthogonal L R H J KA KB) hd
  let n := Fintype.card (Face A A G)
  have hn : 0 < n := Fintype.card_pos
  have hnr : 0 < (n : ℝ) := by exact_mod_cast hn
  have hΔ : (0 : ℝ) < Fintype.card A := by exact_mod_cast Fintype.card_pos
  obtain ⟨ha, _, _⟩ := nativeSoundness_scales_positive hρ hΔ hγ
  obtain ⟨hε, hC, hr, hεn⟩ := nativeNormalizedEnergyThreshold_parameters hρ hΔ hγ hnr
  obtain ⟨hP, hQ⟩ := native_smallWeightSoundness_relative L R H J KA KB hρ hlam hγ hL hR he heDual
  obtain ⟨hnZ, hnX⟩ := native_sector_card_le_faces H J KA KB (G := G) hRank.le
  refine ⟨N.nativeZChecks_surjective KA, N.nativeXChecks_surjective KB, Fintype.card_pos, hnZ, Fintype.card_pos, hnX, ?_⟩
  dsimp only
  intro I _ _ S e ρ hProduct arity hArity layers
  let P := reindexCSSCheck e ZChecks
  let Q := reindexCSSCheck e XChecks
  let horth := reindexCSSChecks_orthogonal e ZChecks XChecks (nativeChecks_orthogonal L R H J KA KB)
  let out := (boundedArityCircuitOutputChannel layers S).mapDensity ρ
  let ε := nativeNormalizedEnergyThreshold rho (Fintype.card A) lam
  let a := nativeRelativeSoundnessRadius rho (Fintype.card A) lam
  have hOut : S.selected.card = n := S.card_selectedCoordinates.symm.trans (Fintype.card_congr e)
  have hLower (hEnergy : realExpectation out (nativeHamiltonian P Q (checkSectorGap 1)) ≤ ε) :
      Real.log (a ^ 2 * (n : ℝ) / 64) ≤ 3 * (layers.length : ℝ) * Real.log arity := by
    obtain ⟨prep, w, hw⟩ := exists_lowEnergy_productWord_of_independentInput layers S ρ hProduct
      (nativeHamiltonian P Q (checkSectorGap 1)) ε hEnergy
    let input := recenteredInputBasis (oneQubitProductBasis prep) w
    have hInput (q : I) : (⟨{q}⟩ : FiniteSubsystem I).OperatorSupportedOnRegister (inputDeparture input q) :=
      recenteredInputBasis_departure_supported _ w q (oneQubitProductBasis_departure_supported prep q)
    have hVar := css_boundedArityCircuit_lowEnergy_depth_bound_of_pair S P Q horth input hInput
      hArity (coordinateWordEquiv e x) (coordinateWordEquiv e z)
      ((reindexCSSCheck_apply_equiv e ZChecks x).trans hx) ((reindexCSSCheck_apply_equiv e XChecks z).trans hz)
      ((coordinateWordEquiv_pairing e x z).trans hp) (hP.reindex e ZChecks XChecks) (hQ.reindex e XChecks ZChecks)
      hC hε hr (by exact_mod_cast hnZ) (by exact_mod_cast hnX) layers (hw.trans_eq hεn.symm)
    rw [hOut] at hVar
    exact log_depth_of_linear_radius_arity n layers.length arity a (a * n) hn ha le_rfl hVar
  refine ⟨hLower, fun β η hβ hDist => ?_⟩
  have hEnergy := nativeNormalized_energy_le_of_gibbs_distance P Q horth
    (reindexCSSCheck_surjective e ZChecks (N.nativeZChecks_surjective KA))
    (reindexCSSCheck_surjective e XChecks (N.nativeXChecks_surjective KB)) n β η out hDist
  exact hLower (hEnergy.trans hβ.le)

/-- At fixed arity at least two, the depth estimate has a positive
coefficient of `log n` beyond a fixed block size. -/
theorem nativePreparationDepth_logarithmic {a : ℝ} (ha : 0 < a) (n arity depth : ℕ)
    (hn : 0 < n) (hArity : 2 ≤ arity) (hLarge : (64 / a ^ 2) ^ 2 ≤ (n : ℝ))
    (h : Real.log (a ^ 2 * (n : ℝ) / 64) ≤ 3 * (depth : ℝ) * Real.log arity) :
    0 < (6 * Real.log arity)⁻¹ ∧ Real.log n / (6 * Real.log arity) ≤ (depth : ℝ) := by
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have hsq : (n : ℝ) ≤ (a ^ 2 * (n : ℝ) / 64) ^ 2 := calc
    _ = (a ^ 2 / 64) ^ 2 * ((64 / a ^ 2) ^ 2 * (n : ℝ)) := by field_simp [ha.ne']
    _ ≤ (a ^ 2 / 64) ^ 2 * ((n : ℝ) * n) := by
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hLarge hn'.le) (sq_nonneg _)
    _ = _ := by ring
  have hLog := Real.log_le_log hn' hsq
  rw [Real.log_pow] at hLog
  have hPos : 0 < Real.log arity := Real.log_pos (by exact_mod_cast (show 1 < arity by omega))
  refine ⟨by positivity, (div_le_iff₀ (by positivity)).mpr ?_⟩
  linarith only [hLog, h]

end

end QLDPCEncoding
