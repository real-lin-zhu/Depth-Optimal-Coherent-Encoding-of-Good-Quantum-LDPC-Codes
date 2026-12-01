import QLDPCEncoding.PauliCosetEnergy
import QLDPCEncoding.PauliJumpDynamics

/-!
# Sitewise Metropolis dynamics for the native check energy

The two directions of each physical Pauli move have the same
Boltzmann-weighted rate. The rate uses only checks flipped by the move.
-/

namespace QLDPCEncoding

open QEC.Coding
open scoped NNReal

noncomputable section

variable {I : Type} [Fintype I] [DecidableEq I]
variable (SX SZ : Submodule Bit (Bits I))

local notation "Ω" => CSSPauliCoset SX SZ
local notation "Jump" => I × NonidentityPauli

def pauliMetropolisRate (energy : Ω → ℝ) (Γ : ℝ≥0) (β : ℝ) (e : Ω) (j : Jump) : ℝ≥0 :=
  ⟨(Γ : ℝ) * min 1 (Real.exp (-β * (energy (applyPauliJump SX SZ e j) - energy e))),
    mul_nonneg Γ.coe_nonneg (le_min zero_le_one (Real.exp_pos _).le)⟩

theorem pauliMetropolisRate_le (energy : Ω → ℝ) (Γ : ℝ≥0) (β : ℝ) (e : Ω) (j : Jump) :
    pauliMetropolisRate SX SZ energy Γ β e j ≤ Γ :=
  mul_le_of_le_one_right Γ.coe_nonneg (min_le_left _ _)

private theorem pauliMetropolis_flux (energy : Ω → ℝ) (Γ : ℝ≥0) (β : ℝ) (e : Ω) (j : Jump) :
    Real.exp (-β * energy e) * pauliMetropolisRate SX SZ energy Γ β e j =
      (Γ : ℝ) * min (Real.exp (-β * energy e)) (Real.exp (-β * energy (applyPauliJump SX SZ e j))) := by
  let f := applyPauliJump SX SZ e j
  change Real.exp (-β * energy e) * ((Γ : ℝ) * min 1 (Real.exp (-β * (energy f - energy e)))) = _
  rw [mul_left_comm, mul_min_of_nonneg _ _ (Real.exp_pos _).le, mul_one, ← Real.exp_add]
  have h : -β * energy e + -β * (energy f - energy e) = -β * energy f := by ring
  rw [h]

theorem pauliMetropolis_detailed_balance (energy : Ω → ℝ) (Γ : ℝ≥0) (β : ℝ) (e : Ω) (j : Jump) :
    let f := applyPauliJump SX SZ e j
    Real.exp (-β * energy e) * pauliMetropolisRate SX SZ energy Γ β e j =
      Real.exp (-β * energy f) * pauliMetropolisRate SX SZ energy Γ β f j := by
  dsimp only
  rw [pauliMetropolis_flux, pauliMetropolis_flux, applyPauliJump_twice, min_comm]

theorem syndromeEnergy_change_on_flipped_checks {κ : Type} [Fintype κ]
    (gap : κ → ℝ) (s flip : Bits κ) :
    syndromeEnergy gap (s + flip) - syndromeEnergy gap s =
      ∑ a ∈ hammingSupport flip, ((if s a + flip a = 0 then 0 else gap a) - (if s a = 0 then 0 else gap a)) := by
  simp only [syndromeEnergy, ← Finset.sum_sub_distrib, Pi.add_apply, hammingSupport, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro a _
  by_cases h : flip a = 0 <;> simp [h]

variable {κZ κX : Type} [Fintype κZ] [Fintype κX]
variable (P : Bits I →ₗ[Bit] Bits κZ) (Q : Bits I →ₗ[Bit] Bits κX)
variable (horth : ∀ p q, wordPairing (parityCheckRow P p) (parityCheckRow Q q) = 0)

local notation "SXr" => LinearCode.carrier (parityCheckRowCode Q)
local notation "SZr" => LinearCode.carrier (parityCheckRowCode P)
local notation "Syn" => cssCosetSyndrome P Q horth

/-- The native Metropolis rates are invariant under changes of logical
class at a fixed current syndrome. -/
theorem nativePauliMetropolis_same_syndrome (gap : κZ ⊕ κX → ℝ) (Γ : ℝ≥0) (β : ℝ)
    (e f : CSSPauliCoset SXr SZr) (he : Syn e = Syn f) (j : Jump) :
    pauliMetropolisRate SXr SZr (cssCosetEnergy P Q horth gap) Γ β e j =
      pauliMetropolisRate SXr SZr (cssCosetEnergy P Q horth gap) Γ β f j := by
  apply Subtype.ext
  change (Γ : ℝ) * min 1 (Real.exp (-β * (syndromeEnergy gap (Syn (applyPauliJump SXr SZr e j)) - syndromeEnergy gap (Syn e)))) = _
  unfold pauliMetropolisRate
  simp only [cssCosetEnergy, applyPauliJump, map_add, he]

end

end QLDPCEncoding
