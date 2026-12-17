import QLDPCEncoding.CayleyFamily
import QLDPCEncoding.UniformNativeProductExpansion

/-!
# Uniform native local data on expanding elementary extensions

Choose a target expansion constant first, amplify the extension walk,
then repeat the paired list to reach the required local degree. The
same local checks satisfy the rank and expansion tests at every seed
size.
-/

namespace QLDPCEncoding

noncomputable section

/-- The indices of inverse pairs in the final amplified extension walk. -/
abbrev ExtensionPairIndex (I : Type) (k₀ k₁ m : ℕ) :=
  Fin (m + 1) × WalkPowerLabel (Bool × Bool × AmplifiedSeedLabel I k₀) k₁

variable {I : Type} [Fintype I] [Nonempty I]
  (H : ℕ → Type) [∀ t, Group (H t)] [∀ t, Fintype (H t)]

set_option maxHeartbeats 800000 in
/-- A uniformly expanding family of finite two-group seeds has one
choice of local degree and local checks at the prescribed rate. -/
theorem exists_uniform_nativeLocalFamily_of_seeds
    (s : ∀ t, I → H t) (inv : Equiv.Perm I)
    (hinv : ∀ t i, s t (inv i) = (s t i)⁻¹) (hG : ∀ t, IsPGroup 2 (H t))
    {seedNorm : ℝ} (hseed0 : 0 ≤ seedNorm) (hseed1 : seedNorm < 1)
    (hseed : ∀ t, WalkNormBound (fun i => Equiv.mulRight (s t i)) seedNorm)
    (minDegree : ℕ) (R : ℝ) (hR : 0 < R) (hR1 : R < 1) :
    ∃ (k₀ : ℕ) (P : Bits (AmplifiedSeedLabel I k₀) →ₗ[Bit] Bits (AmplifiedSeedCheck I k₀)) (k₁ m r : ℕ),
      let B := ExtensionPairIndex I k₀ k₁ m
      ∃ (F J : Matrix (Fin r) (Bool × B) Bit) (rho lam : ℝ),
        minDegree ≤ Fintype.card (Bool × B) ∧ 0 < r ∧ 2 * r < Fintype.card (Bool × B) ∧
        R ≤ (1 - 2 * (r : ℝ) / Fintype.card (Bool × B)) ^ 2 ∧
        0 < rho ∧ 0 ≤ lam ∧ lam < rho ^ 2 / (rho + 4) ∧
        0 < spectralMargin (rho / 2) lam ∧ NativeProductExpansionEvent rho (F, J) ∧
        ∀ t : ℕ,
          let s₀ := (pairedPowerLabels (s t) k₀ 95).generator
          let G := CayleyEdgeExtension s₀ P
          let _ : Fintype G := cayleyEdgeExtensionFintype s₀ P
          let E := cayleyEdgeKernel s₀ P
          let L := pairedPowerLabels (cayleyExtensionLazyGenerator s₀ P) k₁ m
          (∀ e : E, e ^ 2 = 1) ∧ IsPGroup 2 G ∧
            Fintype.card (H t) ≤ Nat.card G ∧ Nat.card (G ⧸ E) ≤ Nat.log 2 (Nat.card G) ∧
            Function.Surjective (augmentedEndpointStack L F).mulVec ∧
            Function.Surjective (augmentedEndpointStack L J).mulVec ∧
            WalkNormBound (fun i => Equiv.mulRight (L.generator i)) lam ∧
            WalkNormBound (fun i => Equiv.mulLeft (L.generator i)) lam := by
  obtain ⟨rho, hrho, N₀, hLocal⟩ := exists_uniform_localData_at_rate R hR hR1
  let N := N₀ + minDegree
  let a := rho / 2
  let lam := a ^ 2 / (2 * (a + 4))
  have ha : 0 < a := half_pos hrho
  have hlam : 0 < lam := by positivity
  have hMul : (a + 4) * lam = a ^ 2 / 2 := by
    have hDen : 0 < a + 4 := by positivity
    dsimp only [lam]
    field_simp [hDen.ne']
  have hGamma : 0 < spectralMargin a lam := by
    rw [spectralMargin, hMul]
    nlinarith only [sq_pos_of_pos ha]
  have hDiff : spectralMargin rho lam - 2 * spectralMargin a lam = 2 * a ^ 2 + 4 * lam := by
    rw [show rho = 2 * a by dsimp only [a]; ring]
    unfold spectralMargin
    ring
  have hgap : lam < rho ^ 2 / (rho + 4) := by
    have hGammaRho : 0 < spectralMargin rho lam := by
      linarith only [hDiff, hGamma, sq_nonneg a, hlam.le]
    apply (lt_div_iff₀ (by positivity : 0 < rho + 4)).mpr
    rw [mul_comm]
    exact sub_pos.mp hGammaRho
  obtain ⟨k₀, P, k₁, hWalks⟩ := exists_expanding_elementary_extensions H s inv hinv hG hseed0 hseed1 hlam hseed
  let B := ExtensionPairIndex I k₀ k₁ N
  let I' := Bool × Bool × AmplifiedSeedLabel I k₀
  have hn : Fintype.card (Bool × B) = 2 * (N + 1) * Fintype.card I' ^ (2 ^ k₁) :=
    card_pairedPowerLabels (I := I') k₁ N
  have hLarge : N ≤ Fintype.card (Bool × B) := by
    rw [hn]
    exact (show N ≤ 2 * (N + 1) by omega).trans (Nat.le_mul_of_pos_right _ (Nat.pow_pos Fintype.card_pos))
  let r := ⌊((1 - Real.sqrt (max R (1 / 4))) / 2) * (Fintype.card (Bool × B) : ℝ)⌋₊
  obtain ⟨hr, hroom, hrate, F, J, hF, hJ, hExp⟩ := hLocal B ((Nat.le_add_right N₀ minDegree).trans hLarge)
  have hdim : 2 * r < Fintype.card (Bool × B) := by
    rw [Fintype.card_prod, Fintype.card_bool]
    change r + 3 ≤ Fintype.card B at hroom
    omega
  refine ⟨k₀, P, k₁, N, r, F, J, rho, lam, (Nat.le_add_left minDegree N₀).trans hLarge, hr, hdim, hrate, hrho, hlam.le, hgap, hGamma, hExp, ?_⟩
  intro t
  let s₀ := (pairedPowerLabels (s t) k₀ 95).generator
  let G := CayleyEdgeExtension s₀ P
  let : Fintype G := cayleyEdgeExtensionFintype s₀ P
  let L := pairedPowerLabels (cayleyExtensionLazyGenerator s₀ P) k₁ N
  have hL (p : Bool × B) : L.inverse p = (!p.1, p.2) := rfl
  obtain ⟨hE, h2, _, hSize, hLog, _, hRight, hLeft⟩ := hWalks t N
  exact ⟨hE, h2, hSize, hLog, (augmentedEndpointStack_surjective_iff_pairedSum L hL F).mpr hF,
    (augmentedEndpointStack_surjective_iff_pairedSum L hL J).mpr hJ, hRight, hLeft⟩

end

end QLDPCEncoding
