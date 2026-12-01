import QLDPCEncoding.CongruenceNativeFamily
import QLDPCEncoding.NativeRecoveryResources

/-!
# Joint recovery on the native logarithmic encoder family

The stronger spectral margin is fixed before choosing the seed size.
The same local tests certify rate, distance, encoding and recovery on
each native block, with uniform residual and resource bounds.
-/

namespace QLDPCEncoding

open Tanner

noncomputable section

variable {I : Type} [Fintype I] [Nonempty I]
  (H : ℕ → Type) [∀ t, _root_.Group (H t)] [seedFintype : ∀ t, Fintype (H t)]

/-- One set of local data gives both encoding and recovery at every level. -/
def HasNativeEncodingRecoveryFamily (s : ∀ t, I → H t) (rate : ℝ) : Prop :=
  ∃ (k₀ : ℕ) (P : Bits (AmplifiedSeedLabel I k₀) →ₗ[Bit] Bits (AmplifiedSeedCheck I k₀)) (k₁ m r : ℕ),
    let B := ExtensionPairIndex I k₀ k₁ m
    let A := Bool × B
    let _ : DecidableEq A := Classical.decEq _
    ∃ (F J : Matrix (Fin r) A Bit) (distance rho lam : ℝ) (seq size depth : ℕ),
      0 < distance ∧ 0 < jointRecoveryRadius rho (Fintype.card A) lam ∧ ∀ t : ℕ,
        let s₀ := (pairedPowerLabels (s t) k₀ 95).generator
        let G := CayleyEdgeExtension s₀ P
        let _ : Fintype G := cayleyEdgeExtensionFintype s₀ P
        let _ : DecidableEq G := Classical.decEq _
        let L := pairedPowerLabels (cayleyExtensionLazyGenerator s₀ P) k₁ m
        let KA := Module.finBasis Bit F.mulVecLin.ker
        let KB := Module.finBasis Bit J.mulVecLin.ker
        @Fintype.card (H t) (seedFintype t) ≤ Fintype.card (Face A A G) ∧
          HasGoodLogarithmicNativeCode L L F J KA KB rate distance ∧
          HasNativeJointRecovery F J KA KB L rho lam seq size depth

set_option maxHeartbeats 800000 in
theorem exists_nativeEncodingRecoveryFamily_of_seeds
    (s : ∀ t, I → H t) (inv : Equiv.Perm I)
    (hinv : ∀ t i, s t (inv i) = (s t i)⁻¹) (hG : ∀ t, IsPGroup 2 (H t))
    {seedNorm : ℝ} (hseed0 : 0 ≤ seedNorm) (hseed1 : seedNorm < 1)
    (hseed : ∀ t, WalkNormBound (fun i => Equiv.mulRight (s t i)) seedNorm)
    (rate : ℝ) (hRate0 : 0 < rate) (hRate1 : rate < 1) : HasNativeEncodingRecoveryFamily H s rate := by
  classical
  obtain ⟨k₀, P, k₁, m, r, F, J, rho, lam, _, hdim, hRate, hRho, hLam, hGap, hGamma, hExp, hFam⟩ :=
    exists_uniform_nativeLocalFamily_of_seeds H s inv hinv hG hseed0 hseed1 hseed rate hRate0 hRate1
  let A := Bool × ExtensionPairIndex I k₀ k₁ m
  let : DecidableEq A := Classical.decEq _
  let KA := Module.finBasis Bit F.mulVecLin.ker
  let KB := Module.finBasis Bit J.mulVecLin.ker
  let distance := relativeDistanceBound rho (Fintype.card A) lam
  have hDegree : (0 : ℝ) < Fintype.card A := by exact_mod_cast Fintype.card_pos
  have hTau := jointRecoveryRadius_pos hRho hDegree hGamma
  obtain ⟨seq, size, depth, hRecovery⟩ := exists_uniform_nativeJointRecovery F J KA KB hRho hLam hGamma hExp.1 hExp.2
  have hGood (t : ℕ) :
      let s₀ := (pairedPowerLabels (s t) k₀ 95).generator
      let G := CayleyEdgeExtension s₀ P
      let _ : Fintype G := cayleyEdgeExtensionFintype s₀ P
      let _ : DecidableEq G := Classical.decEq _
      let L := pairedPowerLabels (cayleyExtensionLazyGenerator s₀ P) k₁ m
      0 < distance ∧ @Fintype.card (H t) (seedFintype t) ≤ Fintype.card (Face A A G) ∧
        HasGoodLogarithmicNativeCode L L F J KA KB rate distance ∧
        HasNativeJointRecovery F J KA KB L rho lam seq size depth := by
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
    have hg : Fintype.card G ≤ Fintype.card (Face A A G) := by
      simp only [Fintype.card_prod, ← Nat.mul_assoc]
      exact Nat.le_mul_of_pos_left _ (Nat.mul_pos Fintype.card_pos Fintype.card_pos)
    exact ⟨h.1, hSize.trans (Nat.card_eq_fintype_card.le.trans hg), h.2, hRecovery L h2 hF hJ hLeft hRight⟩
  exact ⟨k₀, P, k₁, m, r, F, J, distance, rho, lam, seq, size, depth, (hGood 0).1, hTau, fun t => (hGood t).2⟩

end

namespace CongruenceSeed

/-- The unbounded three-dimensional seed family gives native blocks
with exact on-block encoding and both one-round decoders. -/
theorem slThree_exists_nativeEncodingRecoveryFamily (rate : ℝ) (hRate0 : 0 < rate) (hRate1 : rate < 1) :
    HasNativeEncodingRecoveryFamily (Group (Fin 3)) slThreeLazyGenerator rate := by
  obtain ⟨lam, h0, h1, hgap⟩ := slThree_uniform_walkNorm
  exact exists_nativeEncodingRecoveryFamily_of_seeds (Group (Fin 3)) slThreeLazyGenerator slThreeLazyInverseLabel
    slThreeLazyGenerator_inverse (isPGroup_fin_succ 2) h0 h1 hgap rate hRate0 hRate1

end CongruenceSeed

end QLDPCEncoding
