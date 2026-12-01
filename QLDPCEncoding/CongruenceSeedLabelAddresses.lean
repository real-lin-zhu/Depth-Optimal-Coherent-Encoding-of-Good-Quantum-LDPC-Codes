import QLDPCEncoding.CongruenceSeedAddresses
import QLDPCEncoding.CongruenceSLThreeGap

/-!
# Numeric labels for the amplified seed walk

The order of a fixed tree of walk labels determines its product.
Repeated labels retain their multiplicities, and the inverse half of the
paired list is evaluated with address inversion.
-/

namespace QLDPCEncoding.CongruenceSeed.SLThreeAddress

variable {I X G : Type*}

def powerAddress (mul : X → X → X) (s : I → X) :
    (k : ℕ) → WalkPowerLabel I k → X
  | 0 => s
  | k + 1 => fun p => mul (powerAddress mul s k p.1) (powerAddress mul s k p.2)

theorem powerAddress_eq [_root_.Group G] (s : I → X) (mul : X → X → X) (decode : X → G)
    (hmul : ∀ x y, decode (mul x y) = decode x * decode y)
    (k : ℕ) (p : WalkPowerLabel I k) :
    decode (powerAddress mul s k p) = powerWalkGenerator (fun i => decode (s i)) k p := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rcases p with ⟨l, r⟩
    change decode (mul (powerAddress mul s k l) (powerAddress mul s k r)) =
      powerWalkGenerator (fun i => decode (s i)) k l * powerWalkGenerator (fun i => decode (s i)) k r
    rw [hmul, ih, ih]

def pairedAddress (mul : X → X → X) (inv : X → X) (s : I → X) (k m : ℕ)
    (p : Bool × (Fin (m + 1) × WalkPowerLabel I k)) : X :=
  let w := powerAddress mul s k p.2.2
  if p.1 then inv w else w

theorem pairedAddress_eq [_root_.Group G] (s : I → X) (mul : X → X → X) (inv : X → X) (decode : X → G)
    (hmul : ∀ x y, decode (mul x y) = decode x * decode y) (hinv : ∀ x, decode (inv x) = (decode x)⁻¹)
    (k m : ℕ) (p : Bool × (Fin (m + 1) × WalkPowerLabel I k)) :
    decode (pairedAddress mul inv s k m p) =
      (pairedPowerLabels (fun i => decode (s i)) k m).generator p := by
  rcases p with ⟨b, r, w⟩
  cases b <;> simp [pairedAddress, pairedPowerLabels, powerAddress_eq s mul decode hmul, hinv]

def seedGeneratorAddress (t : ℕ) (l : SLThreeLazyLabel) : Ordinal t :=
  (ordinalEquiv t).symm (slThreeLazyGenerator t l)

theorem ordinalEquiv_seedGeneratorAddress (t : ℕ) (l : SLThreeLazyLabel) :
    ordinalEquiv t (seedGeneratorAddress t l) = slThreeLazyGenerator t l :=
  Equiv.apply_symm_apply _ _

def amplifiedSeedAddress (t k : ℕ) (i : AmplifiedSeedLabel SLThreeLazyLabel k) : Ordinal t :=
  pairedAddress ordinalMultiply ordinalInvert (seedGeneratorAddress t) k 95 i

theorem ordinalEquiv_amplifiedSeedAddress (t k : ℕ) (i : AmplifiedSeedLabel SLThreeLazyLabel k) :
    ordinalEquiv t (amplifiedSeedAddress t k i) =
      (pairedPowerLabels (slThreeLazyGenerator t) k 95).generator i := by
  unfold amplifiedSeedAddress
  rw [pairedAddress_eq (seedGeneratorAddress t) _ _ _
    ordinalEquiv_multiply ordinalEquiv_invert, show
      (fun l => ordinalEquiv t (seedGeneratorAddress t l)) = slThreeLazyGenerator t from
      funext (ordinalEquiv_seedGeneratorAddress t)]

end QLDPCEncoding.CongruenceSeed.SLThreeAddress
