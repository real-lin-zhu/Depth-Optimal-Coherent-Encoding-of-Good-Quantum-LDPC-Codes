import QLDPCEncoding.CongruenceEdgeAddresses
import QLDPCEncoding.LogarithmicPeriod
import QLDPCEncoding.UniformNativeLocalFamily

/-!
# Packed group addresses for the native congruence family

The seed table uses the amplified walk labels as indices.
The decoded group and generators are those of the extension used in the
distance and recovery theorems.
-/

namespace QLDPCEncoding.CongruenceSeed.SLThreeAddress

open BinaryKernelElimination

private abbrev SeedLabels (k : ℕ) := AmplifiedSeedLabel SLThreeLazyLabel k
private abbrev SeedChecks (k : ℕ) := AmplifiedSeedCheck SLThreeLazyLabel k

variable {a k₀ : ℕ} (order : Fin a ≃ SeedLabels k₀) (t : ℕ)

def familyBasisTable (P : Matrix (SeedChecks k₀) (SeedLabels k₀) Bit) : State (a * 2 ^ (8 * t)) :=
  Ordered.basisTable order (amplifiedSeedAddress t k₀) P

def familyGeneratorAddress (data : State (a * 2 ^ (8 * t))) (k m : ℕ)
    (i : Bool × ExtensionPairIndex SLThreeLazyLabel k₀ k m) :
    ExtensionAddress data.size t :=
  Ordered.amplifiedAddress order data (amplifiedSeedAddress t k₀) k m i

noncomputable def seedGenerators (t k : ℕ) :
    AmplifiedSeedLabel SLThreeLazyLabel k → Group (Fin 3) t :=
  (pairedPowerLabels (slThreeLazyGenerator t) k 95).generator

local notation "seed" => seedGenerators t k₀

variable [DecidableEq (SeedLabels k₀)]

theorem family_addresses_of_matrix (P : Matrix (SeedChecks k₀) (SeedLabels k₀) Bit) (k m : ℕ) :
    let data := familyBasisTable order t P
    ∃ decode : ExtensionAddress data.size t ≃ CayleyEdgeExtension seed (Matrix.toLin' P),
      (∀ x y, decode (multiplyExtension data x y) = decode x * decode y) ∧
      (∀ x, decode (invertExtension data x) = (decode x)⁻¹) ∧
      (∀ i, decode (familyGeneratorAddress order t data k m i) =
        (pairedPowerLabels (cayleyExtensionLazyGenerator seed (Matrix.toLin' P)) k m).generator i) := by
  classical
  have hs : (fun i => ordinalEquiv t (amplifiedSeedAddress t k₀ i)) = seed :=
    funext (ordinalEquiv_amplifiedSeedAddress t k₀)
  rw [← hs]
  exact ⟨Ordered.decode order (amplifiedSeedAddress t k₀) P,
    Ordered.decode_multiply order (amplifiedSeedAddress t k₀) P,
    Ordered.decode_invert order (amplifiedSeedAddress t k₀) P,
    Ordered.decode_amplified order (amplifiedSeedAddress t k₀) P k m⟩

/-- Packed addresses decode to the group and generators of the native-family theorem. -/
theorem family_addresses (P : Bits (SeedLabels k₀) →ₗ[Bit] Bits (SeedChecks k₀)) (k m : ℕ) :
    let data := familyBasisTable order t (LinearMap.toMatrix' P)
    ∃ decode : ExtensionAddress data.size t ≃ CayleyEdgeExtension seed P,
      (∀ x y, decode (multiplyExtension data x y) = decode x * decode y) ∧
      (∀ x, decode (invertExtension data x) = (decode x)⁻¹) ∧
      (∀ i, decode (familyGeneratorAddress order t data k m i) =
        (pairedPowerLabels (cayleyExtensionLazyGenerator seed P) k m).generator i) := by
  dsimp only
  generalize hM : LinearMap.toMatrix' P = M
  have hLin : Matrix.toLin' M = P := by rw [← hM, Matrix.toLin'_toMatrix']
  rw [← hLin]
  exact family_addresses_of_matrix order t M k m

/-- The fixed-width address occupies exactly the base-two logarithm of the group order. -/
theorem family_address_width (P : Bits (SeedLabels k₀) →ₗ[Bit] Bits (SeedChecks k₀)) :
    let data := familyBasisTable order t (LinearMap.toMatrix' P)
    Nat.log 2 (Nat.card (CayleyEdgeExtension seed P)) = data.size + 8 * t := by
  let data := familyBasisTable order t (LinearMap.toMatrix' P)
  obtain ⟨decode, _, _, _⟩ := family_addresses order t P 0 0
  have card_eq : Nat.card (CayleyEdgeExtension seed P) = 2 ^ (data.size + 8 * t) :=
    (Nat.card_congr ((extensionOrdinal data.size t).trans decode).symm).trans (Nat.card_fin _)
  change Nat.log 2 (Nat.card (CayleyEdgeExtension seed P)) = _
  rw [card_eq, Nat.log_pow (by decide : 1 < 2)]

/-- The rank is fixed locally and the seed quotient has order `2^(8t)`. -/
def familyPeriodExponent (t r : ℕ) : ℕ := Nat.clog 2 (2 * r) + 8 * t

omit [DecidableEq (SeedLabels k₀)] in
theorem family_inversePeriodBound (P : Bits (SeedLabels k₀) →ₗ[Bit] Bits (SeedChecks k₀)) (r : ℕ) :
    inversePeriodBound (CayleyEdgeExtension seed P) r (2 ^ familyPeriodExponent t r) := by
  refine Or.inr ⟨cayleyEdgeKernel seed P, cayleyEdgeKernel_sq seed P, ?_⟩
  have hindex : Nat.card (CayleyEdgeExtension seed P ⧸ cayleyEdgeKernel seed P) = 2 ^ (8 * t) :=
    (Nat.card_congr (cayleyEdgeExtension_quotient seed P).toEquiv).trans (card_group_fin_succ 2 t)
  rw [hindex, familyPeriodExponent, pow_add, ← Nat.mul_assoc]
  exact Nat.mul_le_mul_right _ (Nat.le_pow_clog (by decide : 1 < 2) (2 * r))

end QLDPCEncoding.CongruenceSeed.SLThreeAddress
