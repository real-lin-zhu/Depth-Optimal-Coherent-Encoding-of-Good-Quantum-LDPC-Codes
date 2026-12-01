import QLDPCEncoding.CongruenceNativeFamily
import QLDPCEncoding.NativeDiagonalBlock
import QLDPCEncoding.PairedFlipMatrix

/-!
# The inverse-label separation on expanding elementary extensions
-/

namespace QLDPCEncoding

noncomputable section

variable {I : Type} [Fintype I] [Nonempty I]
  (H : ℕ → Type) [∀ t, Group (H t)] [seedFintype : ∀ t, Fintype (H t)]

/-- One local matrix and its paired column flip give the separation on
an unbounded sequence of native groups. -/
def HasNativeInverseLabelFamily (s : ∀ t, I → H t) : Prop :=
  ∃ (k₀ : ℕ) (P : Bits (AmplifiedSeedLabel I k₀) →ₗ[Bit] Bits (AmplifiedSeedCheck I k₀)) (k₁ m : ℕ),
    let A := Bool × ExtensionPairIndex I k₀ k₁ m
    let _ : DecidableEq A := Classical.decEq _
    let r := Fintype.card A / 4
    ∃ (F : Matrix (Fin r) A Bit) (η lam : ℝ),
      0 < η ∧ η ≤ 1 / 2 ∧ Real.binEntropy η < Real.log 2 / 8 ∧ 0 ≤ lam ∧ lam < η / 2 ∧
        0 < η * (η - lam) ∧ ∀ t : ℕ,
        let s₀ := (pairedPowerLabels (s t) k₀ 95).generator
        let G := CayleyEdgeExtension s₀ P
        let _ : Fintype G := cayleyEdgeExtensionFintype s₀ P
        let _ : DecidableEq G := Classical.decEq _
        let L := pairedPowerLabels (cayleyExtensionLazyGenerator s₀ P) k₁ m
        let J := pairedFlipColumns F
        let KA := Module.finBasis Bit F.mulVecLin.ker
        let KB := Module.finBasis Bit J.mulVecLin.ker
        @Fintype.card (H t) (seedFintype t) ≤ Fintype.card G ∧
          WalkNormBound (fun a => Equiv.mulRight (L.generator a)) lam ∧
          HasNativeInverseLabelBlock L F J KA KB (η * (η - lam))

set_option maxHeartbeats 1600000 in
theorem exists_nativeInverseLabelFamily_of_seeds
    (s : ∀ t, I → H t) (inv : Equiv.Perm I)
    (hinv : ∀ t i, s t (inv i) = (s t i)⁻¹) (hG : ∀ t, IsPGroup 2 (H t))
    {seedNorm : ℝ} (hseed0 : 0 ≤ seedNorm) (hseed1 : seedNorm < 1)
    (hseed : ∀ t, WalkNormBound (fun i => Equiv.mulRight (s t i)) seedNorm) :
    HasNativeInverseLabelFamily H s := by
  classical
  obtain ⟨η, hη, hHalf, hEntropy⟩ := exists_diagonalLocalRadius
  let lam := η / 4
  have hLam : 0 < lam := by dsimp only [lam]; positivity
  have hGap : lam < η / 2 := by dsimp only [lam]; linarith only [hη]
  have hδ : 0 < η * (η - lam) := mul_pos hη (by linarith only [hη, hGap])
  obtain ⟨k₀, P, k₁, hWalks⟩ := exists_expanding_elementary_extensions H s inv hinv hG hseed0 hseed1 hLam hseed
  let m : ℕ := 15
  let B := ExtensionPairIndex I k₀ k₁ m
  let A := Bool × B
  let : DecidableEq A := Classical.decEq _
  let r := Fintype.card A / 4
  have hB : 16 ≤ Fintype.card B := by
    change 16 ≤ Fintype.card (Fin (m + 1) × WalkPowerLabel (Bool × Bool × AmplifiedSeedLabel I k₀) k₁)
    rw [Fintype.card_prod, Fintype.card_fin]
    exact Nat.le_mul_of_pos_right _ Fintype.card_pos
  let initialSeed := (pairedPowerLabels (s 0) k₀ 95).generator
  let initialLabels := pairedPowerLabels (cayleyExtensionLazyGenerator initialSeed P) k₁ m
  obtain ⟨F, hF, hLocal⟩ := exists_diagonalLocalMatrix initialLabels (fun _ => rfl) hB hη hHalf hEntropy
  let J := pairedFlipColumns F
  let KA := Module.finBasis Bit F.mulVecLin.ker
  let KB := Module.finBasis Bit J.mulVecLin.ker
  have hDegree : Fintype.card A = 2 * Fintype.card B := by simp only [A, Fintype.card_prod, Fintype.card_bool]
  have hRows : 0 < Fintype.card (Fin r) := by
    simp only [Fintype.card_fin, r]
    omega
  have hDim : 2 * Fintype.card (Fin r) < Fintype.card A := by
    simp only [Fintype.card_fin, r]
    omega
  refine ⟨k₀, P, k₁, m, F, η, lam, hη, hHalf, hEntropy, hLam.le, hGap, hδ, fun t => ?_⟩
  let s₀ := (pairedPowerLabels (s t) k₀ 95).generator
  let G := CayleyEdgeExtension s₀ P
  let : Fintype G := cayleyEdgeExtensionFintype s₀ P
  let : DecidableEq G := Classical.decEq _
  let L := pairedPowerLabels (cayleyExtensionLazyGenerator s₀ P) k₁ m
  let E := cayleyEdgeKernel s₀ P
  have hFlip (a : A) : L.inverse a = (!a.1, a.2) := rfl
  have hLeft := (augmentedEndpointStack_surjective_iff_pairedSum L hFlip F).mpr hF
  have hRight := (augmentedEndpointStack_surjective_iff_pairedSum L hFlip J).mpr (by
    change Function.Surjective (pairedMatrixSum (pairedFlipColumns F)).mulVec
    rwa [pairedMatrixSum_flipColumns])
  obtain ⟨hE, hTwo, _, hSeed, hIndex, _, hWalk, _⟩ := hWalks t m
  refine ⟨hSeed.trans Nat.card_eq_fintype_card.le, hWalk, ?_⟩
  exact nativeInverseLabelBlock_of_localData L F J KA KB (pairedFlipColumns_rowCode L hFlip F)
    (Fintype.card_fin r) hRows hDim hLeft hRight hTwo E hE hIndex hη hLam.le hGap hWalk hLocal

end

namespace CongruenceSeed

/-- The checked three-dimensional congruence seeds give the example
at unbounded group size with one fixed local choice. -/
theorem slThree_exists_nativeInverseLabelFamily :
    HasNativeInverseLabelFamily (Group (Fin 3)) slThreeLazyGenerator := by
  obtain ⟨lam, h0, h1, hGap⟩ := slThree_uniform_walkNorm
  exact exists_nativeInverseLabelFamily_of_seeds (Group (Fin 3)) slThreeLazyGenerator
    slThreeLazyInverseLabel slThreeLazyGenerator_inverse (isPGroup_fin_succ 2) h0 h1 hGap

end CongruenceSeed

end QLDPCEncoding
