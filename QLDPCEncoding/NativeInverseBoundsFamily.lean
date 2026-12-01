import QLDPCEncoding.CongruenceNativeFamily
import QLDPCEncoding.NativeInverseFeedback

/-!
# Uniform inverse bounds on the exact native encoder family
-/

namespace QLDPCEncoding

open QEC.Coding QEC.Coding.StabilizerCode Tanner

noncomputable section

variable {I : Type} [Fintype I] [Nonempty I]
  (H : ℕ → Type) [∀ t, Group (H t)] [seedFintype : ∀ t, Fintype (H t)]

/-- One local choice gives all the native blocks. Every eligible pair
of systematic pivots on them obeys the inverse bounds with the same
distance and load parameters. -/
def HasNativeInverseBoundsFamily (s : ∀ t, I → H t) (rate : ℝ) : Prop :=
  ∃ (k₀ : ℕ) (P : Bits (AmplifiedSeedLabel I k₀) →ₗ[Bit] Bits (AmplifiedSeedCheck I k₀)) (k₁ m r : ℕ),
    let A := Bool × ExtensionPairIndex I k₀ k₁ m
    let _ : DecidableEq A := Classical.decEq _
    let degree := Fintype.card A
    let v := nativeFreeLoadWeight degree r
    ∃ (F J : Matrix (Fin r) A Bit) (distance : ℝ) (bins : ℕ),
      let δ := distance * degree
      0 < distance ∧ 0 < r ∧ 2 * r < degree ∧
        0 < bins ∧ v ≤ bins ∧ (r : ℝ) * v / bins ≤ δ / 4 ∧
        ∀ t : ℕ,
          let s₀ := (pairedPowerLabels (s t) k₀ 95).generator
          let G := CayleyEdgeExtension s₀ P
          let _ : Fintype G := cayleyEdgeExtensionFintype s₀ P
          let _ : DecidableEq G := Classical.decEq _
          let L := pairedPowerLabels (cayleyExtensionLazyGenerator s₀ P) k₁ m
          let KA := Module.finBasis Bit F.mulVecLin.ker
          let KB := Module.finBasis Bit J.mulVecLin.ker
          @Fintype.card (H t) (seedFintype t) ≤ Fintype.card G ∧
            HasGoodLogarithmicNativeCode L L F J KA KB rate distance ∧
            ∀ (left : SystematicNativePivot L F) (right : SystematicNativePivot L.reverseTranslations J),
              NativePivotScales left .left δ ∧ NativePivotScales right .right δ

set_option maxHeartbeats 1400000 in
theorem exists_nativeInverseBoundsFamily_of_seeds
    (s : ∀ t, I → H t) (inv : Equiv.Perm I)
    (hinv : ∀ t i, s t (inv i) = (s t i)⁻¹) (hG : ∀ t, IsPGroup 2 (H t))
    {seedNorm : ℝ} (hseed0 : 0 ≤ seedNorm) (hseed1 : seedNorm < 1)
    (hseed : ∀ t, WalkNormBound (fun i => Equiv.mulRight (s t i)) seedNorm)
    (rate : ℝ) (hRate0 : 0 < rate) (hRate1 : rate < 1) : HasNativeInverseBoundsFamily H s rate := by
  classical
  obtain ⟨k₀, P, k₁, m, r, F, J, ρ, lam, hRows, hdim, hRate, hρ, hLam, hGap, _, hExp, hFam⟩ :=
    exists_uniform_nativeLocalFamily_of_seeds H s inv hinv hG hseed0 hseed1 hseed rate hRate0 hRate1
  let A := Bool × ExtensionPairIndex I k₀ k₁ m
  let : DecidableEq A := Classical.decEq _
  let KA := Module.finBasis Bit F.mulVecLin.ker
  let KB := Module.finBasis Bit J.mulVecLin.ker
  let distance := relativeDistanceBound ρ (Fintype.card A) lam
  have hDegree : (0 : ℝ) < Fintype.card A := by exact_mod_cast Fintype.card_pos
  have hMargin : 0 < spectralMargin ρ lam := by
    unfold spectralMargin
    rw [mul_comm]
    exact sub_pos.mpr ((lt_div_iff₀ (by positivity : 0 < ρ + 4)).mp hGap)
  have hdist : 0 < distance := by
    dsimp only [distance, relativeDistanceBound, quadraticCoefficient]
    positivity
  have hδ : 0 < distance * (Fintype.card A : ℝ) := mul_pos hdist hDegree
  obtain ⟨bins, hBins, hV, hBin⟩ := exists_treewidth_bin_size (nativeFreeLoadWeight (Fintype.card A) r)
    (by exact_mod_cast hRows : (0 : ℝ) < r) hδ
  refine ⟨k₀, P, k₁, m, r, F, J, distance, bins, hdist, hRows, hdim, hBins, hV, hBin, fun t => ?_⟩
  let s₀ := (pairedPowerLabels (s t) k₀ 95).generator
  let G := CayleyEdgeExtension s₀ P
  let : Fintype G := cayleyEdgeExtensionFintype s₀ P
  let : DecidableEq G := Classical.decEq _
  let L := pairedPowerLabels (cayleyExtensionLazyGenerator s₀ P) k₁ m
  let E := cayleyEdgeKernel s₀ P
  obtain ⟨hE, h₂, hSeed, hLog, hF, hJ, hRight, hLeft⟩ := hFam t
  have hDim : 2 * Fintype.card (Fin r) < Fintype.card A := by simpa only [Fintype.card_fin] using hdim
  have hRows' : 0 < Fintype.card (Fin r) := by simpa only [Fintype.card_fin] using hRows
  have hRate' : rate ≤ (1 - 2 * (Fintype.card (Fin r) : ℝ) / Fintype.card A) ^ 2 := by
    simpa only [Fintype.card_fin] using hRate
  have hGood := (good_logarithmic_nativeCode L L F J KA KB h₂ E hE hLog hF hJ hDim hRate'
    hρ hLam hGap hLeft hRight hExp.1 hExp.2).2
  obtain ⟨d, hd, hdDist⟩ := hGood.2.2.2.2.1
  obtain ⟨N⟩ := exists_nativeNormalization L L F J h₂ hF hJ
  refine ⟨hSeed.trans Nat.card_eq_fintype_card.le, hGood, fun left right => ?_⟩
  obtain ⟨hL, hR⟩ := N.nativePivot_distance_scales KA KB left right hDim hDim hd hdDist
  exact ⟨⟨hRows', hDim, hδ, hL⟩, ⟨hRows', hDim, hδ, hR⟩⟩

end

namespace CongruenceSeed

theorem slThree_exists_nativeInverseBoundsFamily (rate : ℝ) (hRate0 : 0 < rate) (hRate1 : rate < 1) :
    HasNativeInverseBoundsFamily (Group (Fin 3)) slThreeLazyGenerator rate := by
  obtain ⟨lam, h0, h1, hGap⟩ := slThree_uniform_walkNorm
  exact exists_nativeInverseBoundsFamily_of_seeds (Group (Fin 3)) slThreeLazyGenerator
    slThreeLazyInverseLabel slThreeLazyGenerator_inverse (isPGroup_fin_succ 2) h0 h1 hGap rate hRate0 hRate1

end CongruenceSeed

end QLDPCEncoding
