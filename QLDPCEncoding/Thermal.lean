import QLDPCEncoding.Algebra
import QEC.Coding.CSS.GibbsSyndrome.Gibbs
import Mathlib.Tactic.FieldSimp

/-!
# Independent native syndrome bits

Lean-QECert supplies the Gibbs density and its actual syndrome projectors.
Surjectivity of each literal check map is the independence hypothesis needed
to factor the row probabilities over individual bits.
-/

namespace QLDPCEncoding

open QEC.Coding QEC.Coding.CSSGibbs QEC.Semantics

noncomputable section

def boltzmannBit (t : ℝ) (b : Bit) : ℝ := if b ≠ 0 then Real.exp (-t) else 1

/-- Probability of a single check violation at gap parameter (t). -/
def violationProbability (t : ℝ) : ℝ := (1 + Real.exp t)⁻¹

theorem violationProbability_antitone : Antitone violationProbability := by
  intro a b hab
  unfold violationProbability
  rw [inv_le_inv₀ (by positivity) (by positivity)]
  linarith only [Real.exp_le_exp.mpr hab]

theorem nativeThermalBitProbability_le {β n m : ℝ} (hβ : 0 ≤ β) (hm : 0 < m) (hmn : m ≤ n) :
    violationProbability (β * n / (2 * m)) ≤ violationProbability (β / 2) := by
  apply violationProbability_antitone
  apply (le_div_iff₀ (by positivity : 0 < 2 * m)).mpr
  calc
    β / 2 * (2 * m) = β * m := by ring
    _ ≤ β * n := mul_le_mul_of_nonneg_left hmn hβ

/-- A fixed inverse temperature suffices for the manuscript's energy
threshold at every block length with positive native check counts. -/
theorem exists_nativeThermalThreshold (ε η : ℝ) (h : η < ε) :
    ∃ β₀ : ℝ, 0 ≤ β₀ ∧ ∀ β ≥ β₀, ∀ n mX mZ : ℝ,
      0 < mX → mX ≤ n → 0 < mZ → mZ ≤ n →
      (violationProbability (β * n / (2 * mX)) + violationProbability (β * n / (2 * mZ))) / 2 + η < ε := by
  let a := ε - η
  have ha : 0 < a := sub_pos.mpr h
  let β₀ := 2 * Real.log (1 + a⁻¹)
  have hz : 0 ≤ β₀ := mul_nonneg (by norm_num) (Real.log_nonneg (le_add_of_nonneg_right (inv_nonneg.mpr ha.le)))
  have hp : violationProbability (β₀ / 2) < a := by
    have he : β₀ / 2 = Real.log (1 + a⁻¹) := by unfold β₀; ring
    rw [violationProbability, he, Real.exp_log (by positivity)]
    apply (inv_lt_iff_one_lt_mul₀ (by positivity : 0 < 1 + (1 + a⁻¹))).mpr
    have ha' : a * a⁻¹ = 1 := mul_inv_cancel₀ ha.ne'
    nlinarith only [ha, ha']
  refine ⟨β₀, hz, ?_⟩
  intro β hβ n mX mZ hx hxn hz' hzn
  have hb : violationProbability (β / 2) ≤ violationProbability (β₀ / 2) :=
    violationProbability_antitone (div_le_div_of_nonneg_right hβ (by norm_num))
  have hX := (nativeThermalBitProbability_le (hz.trans hβ) hx hxn).trans hb
  have hZ := (nativeThermalBitProbability_le (hz.trans hβ) hz' hzn).trans hb
  dsimp only [a] at hp
  linarith only [hX, hZ, hp]

def syndromeBitProbability (t : ℝ) (b : Bit) : ℝ :=
  if b = 0 then 1 - violationProbability t else violationProbability t

theorem boltzmannBit_normalized (t : ℝ) (b : Bit) :
    boltzmannBit t b / (1 + Real.exp (-t)) = syndromeBitProbability t b := by
  have hpos := Real.exp_pos t
  have hsum : 0 < 1 + Real.exp t := by positivity
  by_cases hb : b = 0 <;>
    simp [boltzmannBit, syndromeBitProbability, violationProbability, hb, Real.exp_neg] <;>
    field_simp <;> ring

variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem weight_factor (t : ℝ) (s : Bits ι) :
    Real.exp (-t * HammingWeight s) = ∏ i, boltzmannBit t (s i) := by
  classical
  simp only [boltzmannBit, Finset.prod_ite, Finset.prod_const, one_pow, mul_one,
    HammingWeight, hammingSupport, ← Real.exp_nat_mul, mul_comm (-t)]

theorem bit_partition (t : ℝ) :
    (∑ s : Bits ι, Real.exp (-t * HammingWeight s)) = (1 + Real.exp (-t)) ^ Fintype.card ι := by
  classical
  simp_rw [weight_factor]
  rw [← Fintype.prod_sum]
  have hbits : (Finset.univ : Finset Bit) = {0, 1} := by decide
  simp [hbits, boltzmannBit]

variable {κ κX κZ : Type} [Fintype κ] [DecidableEq κ]
  [Fintype κX] [DecidableEq κX] [Fintype κZ] [DecidableEq κZ]

local instance (P : Bits ι →ₗ[Bit] Bits κ) : Fintype (LinearMap.range P) :=
  Fintype.ofFinite _

theorem rowPartition_of_surjective (P : Bits ι →ₗ[Bit] Bits κ)
    (hP : Function.Surjective P) (t : ℝ) :
    rowPartition P t = (1 + Real.exp (-t)) ^ Fintype.card κ := by
  let e : LinearMap.range P ≃ Bits κ := Equiv.ofBijective Subtype.val
    ⟨Subtype.val_injective, fun x => ⟨⟨x, hP x⟩, rfl⟩⟩
  calc
    _ = ∑ s : Bits κ, Real.exp (-t * HammingWeight s) :=
      e.sum_comp (fun s => Real.exp (-t * HammingWeight s))
    _ = _ := bit_partition t

theorem rowProbability_bernoulli (P : Bits ι →ₗ[Bit] Bits κ)
    (hP : Function.Surjective P) (t : ℝ) (u : LinearMap.range P) :
    rowProbability P t u = ∏ i, syndromeBitProbability t (u.val i) := by
  simp_rw [← boltzmannBit_normalized]
  rw [rowProbability, rowPartition_of_surjective P hP, weight_factor, Finset.prod_div_distrib,
    Finset.prod_const, Finset.card_univ]

/-- The Born probability of each literal joint syndrome is the product of
independent check-bit probabilities when both check families are independent. -/
theorem gibbs_syndrome_bernoulli
    (P : Bits ι →ₗ[Bit] Bits κZ) (Q : Bits ι →ₗ[Bit] Bits κX)
    (hP : Function.Surjective P) (hQ : Function.Surjective Q)
    (horth : ∀ p q, wordPairing (parityCheckRow P p) (parityCheckRow Q q) = 0)
    (β : ℝ) (z : Bits κZ) (x : Bits κX) :
    LinearMap.trace ℂ (Qubit.QubitRegister ι)
        ((gibbs P Q β).toOperator * projector P Q horth (joinSyndrome z x)) =
      ((∏ i, syndromeBitProbability (2 * β) (z i)) *
        (∏ i, syndromeBitProbability (2 * β) (x i)) : ℝ) := by
  rw [gibbs_joint_trace]
  have hz : z ∈ LinearMap.range P := hP z
  have hx : x ∈ LinearMap.range Q := hQ x
  rw [show jointProbability P Q β (joinSyndrome z x) =
      rowProbability P (2 * β) ⟨z, hz⟩ * rowProbability Q (2 * β) ⟨x, hx⟩ from
        jointProbability_product P Q β ⟨z, hz⟩ ⟨x, hx⟩]
  rw [rowProbability_bernoulli P hP, rowProbability_bernoulli Q hQ]

end

end QLDPCEncoding
