import QLDPCEncoding.ExtensionWalk
import QLDPCEncoding.SeedKernel
import QLDPCEncoding.WalkAmplification

/-!
# A family of expanding elementary extensions

The amplification exponents and the local check are chosen once for the
whole seed family. At each seed size the ambient group is the semidirect
product from the same labelled edge-code construction.
-/

namespace QLDPCEncoding

open QEC.Coding

noncomputable section

abbrev AmplifiedSeedLabel (I : Type*) (k : ℕ) := Bool × (Fin 96 × WalkPowerLabel I k)

abbrev AmplifiedSeedCheck (I : Type*) [Fintype I] (k : ℕ) := Fin (64 * Fintype.card I ^ (2 ^ k))

variable {I : Type*} [Fintype I] [Nonempty I]
  (H : ℕ → Type*) [∀ t, Group (H t)] [∀ t, Fintype (H t)]

/-- The local check and the two word lengths are fixed throughout the
family. The repetition index can grow at the same norm bound. -/
def HasExpandingElementaryExtensions (s : ∀ t, I → H t) (ε : ℝ) : Prop :=
    ∃ (k₀ : ℕ) (P : Bits (AmplifiedSeedLabel I k₀) →ₗ[Bit] Bits (AmplifiedSeedCheck I k₀)) (k₁ : ℕ),
      ∀ t m : ℕ,
        let s₀ := (pairedPowerLabels (s t) k₀ 95).generator
        let X := CayleyEdgeExtension s₀ P
        let _ : Fintype X := cayleyEdgeExtensionFintype s₀ P
        let E := cayleyEdgeKernel s₀ P
        let L := pairedPowerLabels (cayleyExtensionLazyGenerator s₀ P) k₁ m
        (∀ e : E, e ^ 2 = 1) ∧ IsPGroup 2 X ∧
          Nat.card (X ⧸ E) = Fintype.card (H t) ∧ Fintype.card (H t) ≤ Nat.card X ∧
          Nat.card (X ⧸ E) ≤ Nat.log 2 (Nat.card X) ∧
          Nat.log 2 (Nat.card X) ≤ (Fintype.card (AmplifiedSeedLabel I k₀) + 1) * Nat.card (X ⧸ E) ∧
          WalkNormBound (fun i => Equiv.mulRight (L.generator i)) ε ∧
          WalkNormBound (fun i => Equiv.mulLeft (L.generator i)) ε

/-- Uniformly expanding labelled walks on finite 2-groups give uniformly
expanding elementary extensions with logarithmic subgroup index. -/
theorem exists_expanding_elementary_extensions (s : ∀ t, I → H t) (inv : Equiv.Perm I)
    (hinv : ∀ t i, s t (inv i) = (s t i)⁻¹) (hG : ∀ t, IsPGroup 2 (H t))
    {lam ε : ℝ} (h0 : 0 ≤ lam) (h1 : lam < 1) (hε : 0 < ε)
    (hseed : ∀ t, WalkNormBound (fun i => Equiv.mulRight (s t i)) lam) :
    HasExpandingElementaryExtensions H s ε := by
  obtain ⟨k₀, hpow₀⟩ := exists_power_norm_le h0 h1 (by norm_num : (0 : ℝ) < 1 / 128)
  let u := Fintype.card I ^ (2 ^ k₀)
  have hu : 0 < u := Nat.pow_pos Fintype.card_pos
  have hcard : Fintype.card (AmplifiedSeedLabel I k₀) = 192 * u := card_pairedPowerLabels (I := I) k₀ 95
  obtain ⟨P, hP⟩ := exists_seedKernel (AmplifiedSeedLabel I k₀) u hu hcard
  let δ : ℝ := (1 / 64) * (1 / 64 - 1 / 128)
  have hδ : 0 < δ := by norm_num [δ]
  have hnorm₀ := cayleyExtensionNorm_nonneg δ (1 / 128)
  have hnorm₁ := cayleyExtensionNorm_lt_one hδ (by norm_num : (1 / 128 : ℝ) < 1)
  obtain ⟨k₁, hpow₁⟩ := exists_power_norm_le hnorm₀ hnorm₁ hε
  refine ⟨k₀, P, k₁, fun t m => ?_⟩
  let S := pairedPowerLabels (s t) k₀ 95
  let s₀ := S.generator
  let _ : Fintype (CayleyEdgeExtension s₀ P) := cayleyEdgeExtensionFintype s₀ P
  have hseed₀ : WalkNormBound (fun i => Equiv.mulRight (s₀ i)) (1 / 128) :=
    paired_power_norm_le (s t) inv (hinv t) h0 (by norm_num) k₀ 95 hpow₀ (hseed t)
  have hd (v : cayleyEdgeCode s₀ P) (hv : v ≠ 0) :
      δ * Fintype.card (AmplifiedSeedLabel I k₀ × H t) ≤ (HammingWeight v.val : ℝ) := by
    have h := cayleyEdgeCode_distance s₀ P (by norm_num : (0 : ℝ) < 1 / 64) (by norm_num) hseed₀ hP
      v.val v.property (fun hzero => hv (Subtype.ext hzero))
    simpa only [δ, Fintype.card_prod, Nat.cast_mul, mul_assoc] using h
  have hrate : 2 * Fintype.card (AmplifiedSeedCheck I k₀) < Fintype.card (AmplifiedSeedLabel I k₀) := by
    rw [hcard, Fintype.card_fin]
    change 2 * (64 * u) < 192 * u
    omega
  obtain ⟨hlog₁, hlog₂⟩ := cayleyEdgeExtension_log_index s₀ P hrate
  have hindex : Nat.card (CayleyEdgeExtension s₀ P ⧸ cayleyEdgeKernel s₀ P) = Fintype.card (H t) :=
    (Nat.card_congr (cayleyEdgeExtension_quotient s₀ P).toEquiv).trans Nat.card_eq_fintype_card
  have hcardGroup : Fintype.card (H t) ≤ Nat.card (CayleyEdgeExtension s₀ P) := by
    rw [cayleyEdgeExtension_card]
    exact Nat.le_mul_of_pos_left _ (by positivity)
  have hwalk := cayleyExtension_lazy_norm s₀ P (by norm_num : (0 : ℝ) ≤ 1 / 128) (by norm_num) hδ hseed₀ hd
  rw [← cayleyExtensionLazyGenerator_walk] at hwalk
  have hRight := paired_power_norm_le (cayleyExtensionLazyGenerator s₀ P) (cayleyExtensionInverseLabels S.inverse)
    (cayleyExtensionLazyGenerator_inverse s₀ P S.inverse S.generator_inverse) hnorm₀ hε.le k₁ m hpow₁ hwalk
  exact ⟨cayleyEdgeKernel_sq s₀ P, cayleyEdgeExtension_isPGroup s₀ P (hG t), hindex, hcardGroup, hlog₁, hlog₂,
    hRight, PairedLabels.left_norm_of_right _ hRight⟩

/-- Add one copy of the identity for each label of a seed walk. -/
def lazyCayleyGenerator {G : Type*} [Group G] (s : I → G) (i : Bool × I) : G := if i.1 then s i.2 else 1

omit [Fintype I] [Nonempty I] in
theorem lazyCayleyGenerator_step {G : Type*} [Group G] (s : I → G) :
    (fun i => Equiv.mulRight (lazyCayleyGenerator s i)) = lazyWalkSteps (fun i => Equiv.mulRight (s i)) := by
  funext ⟨b, i⟩
  cases b
  · apply Equiv.ext
    intro g
    exact mul_one g
  · rfl

/-- A one-sided seed gap suffices after making the seed walks lazy. -/
theorem exists_expanding_elementary_extensions_of_rayleigh (s : ∀ t, I → H t) (inv : Equiv.Perm I)
    (hinv : ∀ t i, s t (inv i) = (s t i)⁻¹) (hG : ∀ t, IsPGroup 2 (H t))
    {lam ε : ℝ} (h0 : -1 ≤ lam) (h1 : lam < 1) (hε : 0 < ε)
    (hseed : ∀ t (f : H t → ℝ), (∑ x, f x) = 0 →
      ∑ x, f x * walkAverage (fun i => Equiv.mulRight (s t i)) f x ≤ lam * sumSquares f) :
    HasExpandingElementaryExtensions H (fun t => lazyCayleyGenerator (s t)) ε := by
  let r := (Equiv.refl Bool).prodCongr inv
  have hsym (t : ℕ) (i : Bool × I) :
      lazyCayleyGenerator (s t) (r i) = (lazyCayleyGenerator (s t) i)⁻¹ := by
    rcases i with ⟨b, i⟩
    cases b <;> simp [r, lazyCayleyGenerator, hinv]
  have hsq : Real.sqrt ((1 + lam) / 2) < 1 := (Real.sqrt_lt' (by norm_num)).mpr (by linarith)
  apply exists_expanding_elementary_extensions H _ r hsym hG (Real.sqrt_nonneg _) hsq hε
  intro t
  rw [lazyCayleyGenerator_step]
  exact lazyWalkSteps_norm _ h0 (hseed t)

end

end QLDPCEncoding
