import QLDPCEncoding.CorrectableBallProjector
import QLDPCEncoding.PauliJumpDynamics
import QEC.Semantics.Entropy.Convexity

/-!
# Trace-distance lower bound for the physical Pauli ensemble

Each final error class contributes a translated ground ray. The
projector onto the correctable rays captures every class in the ball
and has small equilibrium Gibbs mass on the physical Hilbert space.
-/

namespace QLDPCEncoding

open QEC.Coding QEC.Coding.CSSGibbs QEC.Coding.PauliSymplectic QEC.Coding.StabilizerCode
  QEC.Semantics QEC.Semantics.DensityOperator
open scoped NNReal

noncomputable section

set_option maxHeartbeats 420000

variable {I κZ κX : Type} [Fintype I] [DecidableEq I] [Nonempty I]
  [Fintype κZ] [Fintype κX] [DecidableEq κZ] [DecidableEq κX]
variable (P : Bits I →ₗ[Bit] Bits κZ) (Q : Bits I →ₗ[Bit] Bits κX)
variable (horth : ∀ p q, wordPairing (parityCheckRow P p) (parityCheckRow Q q) = 0)
variable (hP : Function.Surjective P) (hQ : Function.Surjective Q)

local notation "SX" => LinearCode.carrier (parityCheckRowCode (ι := I) Q)
local notation "SZ" => LinearCode.carrier (parityCheckRowCode (ι := I) P)
local notation "Ω" => CSSPauliCoset (I := I) SX SZ
local notation "Reg" => Qubit.QubitRegister I
local notation "Jump" => I × NonidentityPauli

private theorem correctableBallRay_norm_sq (ψ : Reg) (hn : inner ℂ ψ ψ = 1) (e : Ω) :
    ‖correctableBallRay P Q ψ e‖ ^ 2 = 1 := by
  have h := correctableBallRay_normalized P Q ψ hn e
  rw [inner_self_eq_norm_sq_to_K] at h
  exact Complex.ofReal_injective ((Complex.ofReal_pow ‖correctableBallRay P Q ψ e‖ 2).trans h)

private def pauliGroundRayDensity (ψ : Reg) (hn : inner ℂ ψ ψ = 1) (e : Ω) : DensityOperator Reg :=
  pureDensity (correctableBallRay P Q ψ e) (correctableBallRay_norm_sq P Q ψ hn e)

/-- The physical density obtained by averaging the translated pure
ground state over the final Pauli class distribution. -/
def pauliPhysicalEnsemble (rate : Ω → Jump → ℝ≥0) (Γ : ℝ≥0) (hΓ : 0 < Γ) (hRate : ∀ e j, rate e j ≤ Γ)
    (ψ : Reg) (hn : inner ℂ ψ ψ = 1) (t : ℝ≥0) : DensityOperator Reg :=
  convexCombination (H := Reg) (Finset.univ : Finset Ω) (pauliPositionProbability (I := I) SX SZ rate Γ hΓ hRate t)
    (pauliGroundRayDensity P Q ψ hn)
    (fun e _ => pauliPositionProbability_nonneg (I := I) SX SZ rate Γ hΓ hRate t e)
    (pauliPositionProbability_sum_one (I := I) SX SZ rate Γ hΓ hRate t)

private theorem physicalEnsemble_ball_mass {d r : ℕ}
    (rate : Ω → Jump → ℝ≥0) (Γ : ℝ≥0) (hΓ : 0 < Γ) (hRate : ∀ e j, rate e j ≤ Γ)
    (hd : SemanticStabilizerDistance (binaryCSSSourceValidStabilizerOfParityChecks P Q horth) d) (hr : 2 * (r - 1) < d)
    (ψ : Reg) (hψ : projector P Q horth 0 ψ = ψ) (hn : inner ℂ ψ ψ = 1) (t : ℝ≥0) :
    1 - pauliFirstExitProbability (I := I) SX SZ rate Γ hΓ hRate r t ≤
      (LinearMap.trace ℂ Reg (correctableBallProjector P Q ψ (r - 1) * (pauliPhysicalEnsemble P Q rate Γ hΓ hRate ψ hn t).toOperator)).re := by
  classical
  let p : Ω → ℝ := pauliPositionProbability (I := I) SX SZ rate Γ hΓ hRate t
  let V : Operator Reg := correctableBallProjector P Q ψ (r - 1)
  let v : Ω → Reg := correctableBallRay P Q ψ
  have htrace : (LinearMap.trace ℂ Reg (V * (pauliPhysicalEnsemble P Q rate Γ hΓ hRate ψ hn t).toOperator)).re =
      ∑ e, p e * (inner ℂ (v e) (V (v e))).re := by
    simp only [pauliPhysicalEnsemble, convexCombination_toOperator, convexCombinationOperator, pauliGroundRayDensity, pureDensity_toOperator,
      Finset.mul_sum, map_sum, Complex.re_sum]
    apply Finset.sum_congr rfl
    intro e _
    change (LinearMap.trace ℂ Reg (V * ((p e : ℂ) • (InnerProductSpace.rankOne ℂ (v e) (v e)).toLinearMap))).re = _
    rw [mul_smul_comm, map_smul]
    change ((p e : ℂ) • LinearMap.trace ℂ Reg (V.comp (InnerProductSpace.rankOne ℂ (v e) (v e)).toLinearMap)).re = _
    rw [QuditSubsystem.trace_comp_rankOne]
    simp [smul_eq_mul, Complex.mul_re]
  have hbound : (∑ e ∈ pauliCorrectableBall (I := I) SX SZ r, p e) ≤ ∑ e, p e * (inner ℂ (v e) (V (v e))).re := by
    rw [pauliCorrectableBall, Finset.sum_filter]
    apply Finset.sum_le_sum
    intro e _
    by_cases h : cssCosetWeight SX SZ e < r
    · have hv : V (v e) = v e := correctableBallProjector_on_ray P Q horth hd hr ψ hψ hn e (by omega)
      rw [if_pos h, hv]
      have hi : inner ℂ (v e) (v e) = 1 := correctableBallRay_normalized P Q ψ hn e
      simp only [hi, Complex.one_re, mul_one, le_refl]
    · rw [if_neg h]
      exact mul_nonneg (pauliPositionProbability_nonneg (I := I) SX SZ rate Γ hΓ hRate t e)
        (correctableBallProjector_born_nonneg P Q ψ (v e) (r - 1))
  exact (pauliPositionProbability_ball_ge (I := I) SX SZ rate Γ hΓ hRate r t).trans (hbound.trans_eq htrace.symm)

/-- Before recovery the physical trace distance is at least one minus
the inverse logical multiplicity and the first-exit probability. -/
theorem pauliPhysicalEnsemble_traceDistance_ge {d r : ℕ}
    (rate : Ω → Jump → ℝ≥0) (Γ : ℝ≥0) (hΓ : 0 < Γ) (hRate : ∀ e j, rate e j ≤ Γ)
    (hd : SemanticStabilizerDistance (binaryCSSSourceValidStabilizerOfParityChecks P Q horth) d) (hr : 2 * (r - 1) < d)
    (ψ : Reg) (hψ : projector P Q horth 0 ψ = ψ) (hn : inner ℂ ψ ψ = 1)
    (gap : κZ ⊕ κX → ℝ) (β : ℝ) (t : ℝ≥0) :
    1 - (multiplicity P Q : ℝ)⁻¹ - pauliFirstExitProbability (I := I) SX SZ rate Γ hΓ hRate r t ≤
      physicalTraceDistance (pauliPhysicalEnsemble P Q rate Γ hΓ hRate ψ hn t) (nativeGibbs P Q horth hP hQ gap β) :=
  physical_mixing_bound (correctableBallProjector P Q ψ (r - 1))
    (correctableBallProjector_isStarProjection P Q horth hd hr ψ hψ hn) _ _ _ _
    (physicalEnsemble_ball_mass P Q horth rate Γ hΓ hRate hd hr ψ hψ hn t)
    (correctableBallProjector_gibbs_le P Q horth hP hQ hd hr ψ hψ hn gap β)

theorem pauliPhysicalEnsemble_far_of_small_exit {d r : ℕ}
    (rate : Ω → Jump → ℝ≥0) (Γ : ℝ≥0) (hΓ : 0 < Γ) (hRate : ∀ e j, rate e j ≤ Γ)
    (hd : SemanticStabilizerDistance (binaryCSSSourceValidStabilizerOfParityChecks P Q horth) d) (hr : 2 * (r - 1) < d)
    (hk : 2 ≤ multiplicity P Q) (ψ : Reg) (hψ : projector P Q horth 0 ψ = ψ) (hn : inner ℂ ψ ψ = 1)
    (gap : κZ ⊕ κX → ℝ) (β : ℝ) (t : ℝ≥0) (he : pauliFirstExitProbability (I := I) SX SZ rate Γ hΓ hRate r t ≤ 1 / 8) :
    (3 : ℝ) / 8 ≤ physicalTraceDistance (pauliPhysicalEnsemble P Q rate Γ hΓ hRate ψ hn t) (nativeGibbs P Q horth hP hQ gap β) := by
  have hd' := pauliPhysicalEnsemble_traceDistance_ge P Q horth hP hQ rate Γ hΓ hRate hd hr ψ hψ hn gap β t
  have hm : (multiplicity P Q : ℝ)⁻¹ ≤ 1 / 2 := by
    rw [one_div, inv_le_inv₀ (by exact_mod_cast multiplicity_pos P Q) (by norm_num)]
    exact_mod_cast hk
  linarith only [hd', hm, he]

end

end QLDPCEncoding
