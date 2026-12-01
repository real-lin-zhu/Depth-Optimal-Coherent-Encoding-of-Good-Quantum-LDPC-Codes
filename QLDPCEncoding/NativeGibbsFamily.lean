import QLDPCEncoding.NativeThermalPreparation
import QLDPCEncoding.NativeRecoveryFamily
import QLDPCEncoding.NativeGroundPreparation
import QLDPCEncoding.NativeLowEnergyDepth

/-!
# Scheduled Gibbs preparation on the exact native encoder family
-/

namespace QLDPCEncoding

open QEC.Coding QEC.Coding.CSSGibbs QEC.Coding.PauliSymplectic QEC.Semantics Tanner

noncomputable section

set_option synthInstance.maxSize 16384
set_option synthInstance.maxHeartbeats 200000

section SingleBlock

variable {A C E F G : Type} [Group G] [Nonempty A]
  [Fintype A] [Fintype C] [Fintype E] [Fintype F] [Fintype G]
  [DecidableEq A] [DecidableEq C] [DecidableEq E] [DecidableEq F] [DecidableEq G]
  (L R : PairedLabels A G) (H J : Matrix C A Bit)
  (KA : Module.Basis E Bit (LinearMap.ker H.mulVecLin)) (KB : Module.Basis F Bit (LinearMap.ker J.mulVecLin))

/-- A clean diagonalizing schedule and exact Gibbs preparation for the
Hamiltonian with the manuscript's block-size scaling. -/
def HasNativeEncodingGibbsCircuits : Prop :=
  ∃ (P : SystematicNativePivot L H) (Q : SystematicNativePivot R.reverseTranslations J),
    let _ : Fintype (SystematicFreeSites P Q) := Fintype.ofFinite _
    let _ : DecidableEq (SystematicFreeSites P Q) :=
      inferInstanceAs (DecidableEq {p : Face A A G // p ∉ systematicXSites P Q ∪ systematicZSites P Q})
    let Sites := NativeSyndromeSites E C C F G
    let Logical := SystematicFreeSites P Q
    let U := nativeSyndromeUnitary P Q KA KB
    let checks := binaryCSSParityCheckGenerators (nativeZChecks L R H J KA) (nativeXChecks L R H J KB)
    Fintype.card Logical = (Fintype.card A - 2 * Fintype.card C) ^ 2 * Fintype.card G ∧
      Fintype.card Sites + Fintype.card Logical = Fintype.card (Face A A G) ∧
      HasNativeLogarithmicThermalCircuit P Q KA KB ∧
      (∀ a : Sites,
        U.symm.toLinearEquiv.toLinearMap.comp ((toQubitOperator (checks a)).comp U.toLinearEquiv.toLinearMap) =
          toQubitOperator (cssZCheck (Pi.single (Sum.inl a : Sites ⊕ Logical) 1))) ∧
      ∀ β : ℝ, HasNativeScheduledGibbsPreparation P Q KA KB (checkSectorGap (Fintype.card (Face A A G))) β

set_option maxHeartbeats 1200000 in
theorem nativeEncodingGibbsCircuits_of_rank (hG : IsPGroup 2 G) (V : Subgroup G)
    (hV : ∀ e : V, e ^ 2 = 1) (hIndex : Nat.card (G ⧸ V) ≤ Nat.log 2 (Nat.card G))
    (hH : Function.Surjective (augmentedEndpointStack L H).mulVec)
    (hJ : Function.Surjective (augmentedEndpointStack R J).mulVec) :
    HasNativeEncodingGibbsCircuits L R H J KA KB := by
  obtain ⟨P⟩ := exists_systematicNativePivot hG L H hH
  have hJ' : Function.Surjective (augmentedEndpointStack R.reverseTranslations J).mulVec := hJ
  obtain ⟨Q⟩ := exists_systematicNativePivot hG R.reverseTranslations J hJ'
  let : Fintype (SystematicFreeSites P Q) := Fintype.ofFinite _
  refine ⟨P, Q, ?_, ?_, ?_, ?_, ?_⟩
  · change Fintype.card (SystematicFreeSites P Q) = _
    rw [← Nat.card_eq_fintype_card]
    simpa only [pow_two] using systematic_card_free P Q
  · exact nativeSyndromeInput_card P Q KA KB
  · exact exists_nativeLogarithmicThermalCircuit P Q KA KB hG V hV hIndex
  · exact nativeSyndromeUnitary_diagonalizes P Q KA KB
  · intro β
    exact exists_nativeScheduledGibbsPreparation P Q KA KB hG V hV hIndex _ β

end SingleBlock

section Family

variable {I : Type} [Fintype I] [Nonempty I]
  (H : ℕ → Type) [∀ t, _root_.Group (H t)] [seedFintype : ∀ t, Fintype (H t)]

/-- Encoding, both decoders, and the thermal circuit use one set of
local matrices on every block. -/
def HasNativeEncodingRecoveryGibbsFamily (s : ∀ t, I → H t) (rate : ℝ) : Prop :=
  ∃ (k₀ : ℕ) (P : Bits (AmplifiedSeedLabel I k₀) →ₗ[Bit] Bits (AmplifiedSeedCheck I k₀)) (k₁ m r : ℕ),
    let A := Bool × ExtensionPairIndex I k₀ k₁ m
    let _ : DecidableEq A := Classical.decEq _
    ∃ (F J : Matrix (Fin r) A Bit) (distance rho lam : ℝ) (seq size depth : ℕ),
      0 < distance ∧ 0 < jointRecoveryRadius rho (Fintype.card A) lam ∧
        0 < nativeRelativeSoundnessRadius rho (Fintype.card A) lam ∧
        0 < nativeNormalizedEnergyThreshold rho (Fintype.card A) lam ∧ ∀ t : ℕ,
        let s₀ := (pairedPowerLabels (s t) k₀ 95).generator
        let G := CayleyEdgeExtension s₀ P
        let _ : Fintype G := cayleyEdgeExtensionFintype s₀ P
        let _ : DecidableEq G := Classical.decEq _
        let L := pairedPowerLabels (cayleyExtensionLazyGenerator s₀ P) k₁ m
        let KA := Module.finBasis Bit F.mulVecLin.ker
        let KB := Module.finBasis Bit J.mulVecLin.ker
        @Fintype.card (H t) (seedFintype t) ≤ Fintype.card (Face A A G) ∧
          HasGoodLogarithmicNativeCode L L F J KA KB rate distance ∧ HasNativeJointRecovery F J KA KB L rho lam seq size depth ∧
          HasNativeEncodingGibbsCircuits L L F J KA KB ∧ HasNativeGroundStatePreparation L L F J KA KB ∧
          HasNativePreparationDepthLowerBounds L L F J KA KB rho lam

set_option maxHeartbeats 1200000 in
theorem exists_nativeEncodingRecoveryGibbsFamily_of_seeds
    (s : ∀ t, I → H t) (inv : Equiv.Perm I)
    (hinv : ∀ t i, s t (inv i) = (s t i)⁻¹) (hG : ∀ t, IsPGroup 2 (H t))
    {seedNorm : ℝ} (hseed0 : 0 ≤ seedNorm) (hseed1 : seedNorm < 1)
    (hseed : ∀ t, WalkNormBound (fun i => Equiv.mulRight (s t i)) seedNorm)
    (rate : ℝ) (hRate0 : 0 < rate) (hRate1 : rate < 1) : HasNativeEncodingRecoveryGibbsFamily H s rate := by
  classical
  obtain ⟨k₀, P, k₁, m, r, F, J, rho, lam, hRows, hdim, hRate, hRho, hLam, hGap, hGamma, hExp, hFam⟩ :=
    exists_uniform_nativeLocalFamily_of_seeds H s inv hinv hG hseed0 hseed1 hseed rate hRate0 hRate1
  let A := Bool × ExtensionPairIndex I k₀ k₁ m
  let : DecidableEq A := Classical.decEq _
  let KA := Module.finBasis Bit F.mulVecLin.ker
  let KB := Module.finBasis Bit J.mulVecLin.ker
  let distance := relativeDistanceBound rho (Fintype.card A) lam
  have hDegree : (0 : ℝ) < Fintype.card A := by exact_mod_cast Fintype.card_pos
  have hTau := jointRecoveryRadius_pos hRho hDegree hGamma
  have hMargin : 0 < spectralMargin rho lam := by
    unfold spectralMargin
    rw [mul_comm]
    exact sub_pos.mpr ((lt_div_iff₀ (by positivity : 0 < rho + 4)).mp hGap)
  obtain ⟨hSound, _, hEnergy⟩ := nativeSoundness_scales_positive hRho hDegree hMargin
  have hDistance : 0 < distance := by
    change 0 < relativeDistanceBound rho (Fintype.card A) lam
    unfold relativeDistanceBound quadraticCoefficient
    positivity
  obtain ⟨seq, size, depth, hRecovery⟩ := exists_uniform_nativeJointRecovery F J KA KB hRho hLam hGamma hExp.1 hExp.2
  refine ⟨k₀, P, k₁, m, r, F, J, distance, rho, lam, seq, size, depth, hDistance, hTau, hSound, hEnergy, fun t => ?_⟩
  let s₀ := (pairedPowerLabels (s t) k₀ 95).generator
  let G := CayleyEdgeExtension s₀ P
  let : Fintype G := cayleyEdgeExtensionFintype s₀ P
  let : DecidableEq G := Classical.decEq _
  let L := pairedPowerLabels (cayleyExtensionLazyGenerator s₀ P) k₁ m
  let E := cayleyEdgeKernel s₀ P
  obtain ⟨hE, h2, hSize, hLog, hF, hJ, hRight, hLeft⟩ := hFam t
  have hb : 2 * Fintype.card (Fin r) < Fintype.card A := by simpa only [Fintype.card_fin] using hdim
  have hr : rate ≤ (1 - 2 * (Fintype.card (Fin r) : ℝ) / Fintype.card A) ^ 2 := by
    simpa only [Fintype.card_fin] using hRate
  have h := good_logarithmic_nativeCode L L F J KA KB h2 E hE hLog hF hJ hb hr hRho hLam hGap hLeft hRight hExp.1 hExp.2
  obtain ⟨_, _, _, _, ⟨d, hd, _⟩, hEncoder⟩ := h.2
  have hg : Fintype.card G ≤ Fintype.card (Face A A G) := by
    simp only [Fintype.card_prod, ← Nat.mul_assoc]
    exact Nat.le_mul_of_pos_left _ (Nat.mul_pos Fintype.card_pos Fintype.card_pos)
  exact ⟨hSize.trans (Nat.card_eq_fintype_card.le.trans hg), h.2, hRecovery L h2 hF hJ hLeft hRight,
    nativeEncodingGibbsCircuits_of_rank L L F J KA KB h2 E hE hLog hF hJ,
    nativeGroundStatePreparation_of_logarithmicEncoder L L F J KA KB hEncoder,
    native_preparationDepthLowerBounds L L F J KA KB h2 hF hJ (by simpa) hb hd hRho hLam hMargin
      hLeft hRight hExp.1 hExp.2⟩

end Family

namespace CongruenceSeed

theorem slThree_exists_nativeEncodingRecoveryGibbsFamily (rate : ℝ) (hRate0 : 0 < rate) (hRate1 : rate < 1) :
    HasNativeEncodingRecoveryGibbsFamily (Group (Fin 3)) slThreeLazyGenerator rate := by
  obtain ⟨lam, h0, h1, hgap⟩ := slThree_uniform_walkNorm
  exact exists_nativeEncodingRecoveryGibbsFamily_of_seeds (Group (Fin 3)) slThreeLazyGenerator slThreeLazyInverseLabel
    slThreeLazyGenerator_inverse (isPGroup_fin_succ 2) h0 h1 hgap rate hRate0 hRate1

end CongruenceSeed

end

end QLDPCEncoding
