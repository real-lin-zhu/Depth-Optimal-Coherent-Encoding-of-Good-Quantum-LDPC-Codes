import QLDPCEncoding.LabelledFaces
import QLDPCEncoding.WalkEnergy
import Mathlib.Algebra.Order.Archimedean.Basic

/-!
# Amplification and inverse-label pairing of a Cayley walk

Squaring uses ordered pairs of labels, so words representing the same
element retain their multiplicities. Each resulting word is paired with
its formal inverse, with repetition available at every positive count.
-/

namespace QLDPCEncoding

noncomputable section

def WalkPowerLabel (I : Type*) : ℕ → Type _
  | 0 => I
  | k + 1 => WalkPowerLabel I k × WalkPowerLabel I k

variable {I G : Type*}

instance walkPowerLabelFintype [Fintype I] : (k : ℕ) → Fintype (WalkPowerLabel I k)
  | 0 => inferInstanceAs (Fintype I)
  | k + 1 => by
    let _ := walkPowerLabelFintype k
    exact (inferInstance : Fintype (WalkPowerLabel I k × WalkPowerLabel I k))

instance walkPowerLabelNonempty [Nonempty I] : (k : ℕ) → Nonempty (WalkPowerLabel I k)
  | 0 => inferInstanceAs (Nonempty I)
  | k + 1 => by
    let _ := walkPowerLabelNonempty k
    exact (inferInstance : Nonempty (WalkPowerLabel I k × WalkPowerLabel I k))

theorem card_walkPowerLabel [Fintype I] (k : ℕ) : Fintype.card (WalkPowerLabel I k) = Fintype.card I ^ (2 ^ k) := by
  induction k with
  | zero => simp only [pow_zero, pow_one]; rfl
  | succ k ih =>
    change Fintype.card (WalkPowerLabel I k × WalkPowerLabel I k) = _
    rw [Fintype.card_prod, ih, pow_succ (2 : ℕ) k, pow_mul, pow_two]

variable [Group G]

def powerWalkGenerator (s : I → G) : (k : ℕ) → WalkPowerLabel I k → G
  | 0 => s
  | k + 1 => fun p => powerWalkGenerator s k p.1 * powerWalkGenerator s k p.2

private def inversePowerLabels (r : Equiv.Perm I) : (k : ℕ) → Equiv.Perm (WalkPowerLabel I k)
  | 0 => r
  | k + 1 => (Equiv.prodComm _ _).trans ((inversePowerLabels r k).prodCongr (inversePowerLabels r k))

private theorem powerWalkGenerator_inverse (s : I → G) (r : Equiv.Perm I) (h : ∀ i, s (r i) = (s i)⁻¹)
    (k : ℕ) (x : WalkPowerLabel I k) :
    powerWalkGenerator s k (inversePowerLabels r k x) = (powerWalkGenerator s k x)⁻¹ := by
  induction k with
  | zero => exact h x
  | succ k ih =>
    rcases x with ⟨i, j⟩
    change powerWalkGenerator s k (inversePowerLabels r k j) * powerWalkGenerator s k (inversePowerLabels r k i) =
      (powerWalkGenerator s k i * powerWalkGenerator s k j)⁻¹
    simp only [ih, mul_inv_rev]

/-- The extra Boolean bit chooses a word or its inverse. The other extra
index repeats the entire paired list. -/
def pairedPowerLabels (s : I → G) (k m : ℕ) : PairedLabels (Bool × (Fin (m + 1) × WalkPowerLabel I k)) G where
  generator p := if p.1 then (powerWalkGenerator s k p.2.2)⁻¹ else powerWalkGenerator s k p.2.2
  inverse := Equiv.boolNot.prodCongr (Equiv.refl _)
  involutive := by rintro ⟨b, i⟩; cases b <;> rfl
  different := by
    rintro ⟨b, i⟩ h
    have he : (!b) = b := congrArg Prod.fst h
    cases b <;> contradiction
  generator_inverse := by rintro ⟨b, i⟩; cases b <;> simp

theorem card_pairedPowerLabels [Fintype I] (k m : ℕ) :
    Fintype.card (Bool × (Fin (m + 1) × WalkPowerLabel I k)) = 2 * (m + 1) * Fintype.card I ^ (2 ^ k) := by
  rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_bool, Fintype.card_fin, card_walkPowerLabel, Nat.mul_assoc]

variable [Fintype I] [Nonempty I] [Fintype G]

theorem powerWalkGenerator_norm (s : I → G) {lam : ℝ}
    (h : WalkNormBound (fun i => Equiv.mulRight (s i)) lam) (k : ℕ) :
    WalkNormBound (fun i => Equiv.mulRight (powerWalkGenerator s k i)) (lam ^ (2 ^ k)) := by
  induction k with
  | zero =>
    rw [pow_zero, pow_one]
    change WalkNormBound (fun i : I => Equiv.mulRight (s i)) lam
    exact h
  | succ k ih =>
    have he : (fun i => Equiv.mulRight (powerWalkGenerator s (k + 1) i)) =
        composedWalkSteps (fun i => Equiv.mulRight (powerWalkGenerator s k i))
          (fun i => Equiv.mulRight (powerWalkGenerator s k i)) := by
      funext ⟨i, j⟩
      ext g
      change g * (powerWalkGenerator s k i * powerWalkGenerator s k j) =
        g * powerWalkGenerator s k i * powerWalkGenerator s k j
      rw [mul_assoc]
    rw [he, pow_succ (2 : ℕ) k, pow_mul, pow_two]
    exact ih.compose ih

omit [Fintype G] in
private theorem walkAverage_pairedPowerLabels (s : I → G) (r : Equiv.Perm I) (h : ∀ i, s (r i) = (s i)⁻¹)
    (k m : ℕ) (f : G → ℝ) :
    walkAverage (fun i => Equiv.mulRight ((pairedPowerLabels s k m).generator i)) f =
      walkAverage (fun i => Equiv.mulRight (powerWalkGenerator s k i)) f := by
  funext g
  have hsum : (∑ i, f (g * (powerWalkGenerator s k i)⁻¹)) = ∑ i, f (g * powerWalkGenerator s k i) := by
    have he := Equiv.sum_comp (inversePowerLabels r k) (fun i => f (g * powerWalkGenerator s k i))
    simpa only [Function.comp_apply, powerWalkGenerator_inverse s r h] using he
  have hm : (Fintype.card (Fin (m + 1)) : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hk : (Fintype.card (WalkPowerLabel I k) : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  simp only [walkAverage, pairedPowerLabels, Fintype.sum_prod_type, Fintype.sum_bool, Fintype.card_prod, Fintype.card_bool,
    Bool.false_eq_true, if_false, ite_true, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Nat.cast_mul, Nat.cast_ofNat]
  change ((Fintype.card (Fin (m + 1)) : ℝ) * (∑ i, f (g * (powerWalkGenerator s k i)⁻¹)) +
      (Fintype.card (Fin (m + 1)) : ℝ) * (∑ i, f (g * powerWalkGenerator s k i))) /
      (2 * ((Fintype.card (Fin (m + 1)) : ℝ) * Fintype.card (WalkPowerLabel I k))) =
    (∑ i, f (g * powerWalkGenerator s k i)) / Fintype.card (WalkPowerLabel I k)
  rw [hsum]
  field_simp
  ring

theorem exists_power_norm_le {lam ε : ℝ} (h0 : 0 ≤ lam) (h1 : lam < 1) (hε : 0 < ε) :
    ∃ k : ℕ, lam ^ (2 ^ k) ≤ ε := by
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one hε h1
  exact ⟨k, (pow_le_pow_of_le_one h0 h1.le (show k ≤ 2 ^ k from Nat.lt_two_pow_self.le)).trans hk.le⟩

theorem paired_power_norm_le (s : I → G) (r : Equiv.Perm I) (hinv : ∀ i, s (r i) = (s i)⁻¹)
    {lam ε : ℝ} (h0 : 0 ≤ lam) (hε : 0 ≤ ε) (k m : ℕ) (hpow : lam ^ (2 ^ k) ≤ ε)
    (h : WalkNormBound (fun i => Equiv.mulRight (s i)) lam) :
    WalkNormBound (fun i => Equiv.mulRight ((pairedPowerLabels s k m).generator i)) ε := by
  intro f hf
  rw [walkAverage_pairedPowerLabels s r hinv]
  exact (powerWalkGenerator_norm s h k f hf).trans
    (mul_le_mul_of_nonneg_right ((sq_le_sq₀ (pow_nonneg h0 _) hε).mpr hpow) (sumSquares_nonneg _))

/-- Every smaller positive norm bound is reached at one fixed word
length, and repetition preserves that bound. -/
theorem exists_paired_power_norm (s : I → G) (r : Equiv.Perm I) (hinv : ∀ i, s (r i) = (s i)⁻¹)
    {lam ε : ℝ} (h0 : 0 ≤ lam) (h1 : lam < 1) (hε : 0 < ε)
    (h : WalkNormBound (fun i => Equiv.mulRight (s i)) lam) :
    ∃ k : ℕ, ∀ m : ℕ,
      WalkNormBound (fun i => Equiv.mulRight ((pairedPowerLabels s k m).generator i)) ε := by
  obtain ⟨k, hpow⟩ := exists_power_norm_le h0 h1 hε
  exact ⟨k, fun m => paired_power_norm_le s r hinv h0 hε.le k m hpow h⟩

omit [Nonempty I] in
theorem PairedLabels.left_norm_of_right (L : PairedLabels I G) {lam : ℝ}
    (h : WalkNormBound (fun i => Equiv.mulRight (L.generator i)) lam) :
    WalkNormBound (fun i => Equiv.mulLeft (L.generator i)) lam := by
  intro f hf
  let u : G → ℝ := f ∘ Equiv.inv G
  have hmean : ∑ g, u g = 0 := (Equiv.sum_comp (Equiv.inv G) f).trans hf
  have he (g : G) : walkAverage (fun i => Equiv.mulLeft (L.generator i)) f g =
      walkAverage (fun i => Equiv.mulRight (L.generator i)) u g⁻¹ := by
    unfold walkAverage
    congr 1
    have hw := Equiv.sum_comp L.inverse (fun i => f (L.generator i * g))
    change (∑ i, f (L.generator i * g)) = ∑ i, f ((g⁻¹ * L.generator i)⁻¹)
    simpa only [mul_inv_rev, inv_inv, L.generator_inverse] using hw.symm
  have hs : sumSquares u = sumSquares f := Equiv.sum_comp (Equiv.inv G) (fun g => f g ^ 2)
  have hs' : sumSquares (walkAverage (fun i => Equiv.mulLeft (L.generator i)) f) =
      sumSquares (walkAverage (fun i => Equiv.mulRight (L.generator i)) u) := by
    simp only [sumSquares, he]
    exact Equiv.sum_comp (Equiv.inv G) (fun g => walkAverage (fun i => Equiv.mulRight (L.generator i)) u g ^ 2)
  rw [hs']
  exact (h u hmean).trans_eq (congrArg (lam ^ 2 * ·) hs)

end

end QLDPCEncoding
