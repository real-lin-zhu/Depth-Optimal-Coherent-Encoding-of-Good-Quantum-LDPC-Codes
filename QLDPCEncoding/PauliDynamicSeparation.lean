import QLDPCEncoding.PauliExitExponent
import QLDPCEncoding.PauliMetropolis
import QLDPCEncoding.PauliPhysicalMixing
import QLDPCEncoding.PauliRecoveredEnsemble
import QLDPCEncoding.SyndromeClustering

/-!
# Passive storage and physical mixing

The same finite first-exit estimate controls the recovery failure
weight and the distance from the native Gibbs state. The Metropolis
instance uses the literal CSS check energy and its detailed balance.
-/

namespace QLDPCEncoding

open QEC.Coding QEC.Coding.CSSGibbs QEC.Coding.PauliSymplectic QEC.Coding.StabilizerCode QEC.Semantics
open scoped NNReal

noncomputable section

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

theorem pauli_storage_and_mixing_of_exit_bound {d r : ℕ}
    (hd : SemanticStabilizerDistance (binaryCSSSourceValidStabilizerOfParityChecks P Q horth) d)
    (hr : 2 * (r - 1) < d) (rate : Ω → Jump → ℝ≥0) (Γ : ℝ≥0) (hΓ : 0 < Γ)
    (hRate : ∀ e j, rate e j ≤ Γ) (gap : κZ ⊕ κX → ℝ) (β : ℝ) (t : ℝ≥0) (bound : ℝ)
    (hexit : pauliFirstExitProbability (I := I) SX SZ rate Γ hΓ hRate r t ≤ bound) :
    recoveryFailureBound P Q horth (pauliRecoveredProcess P Q horth rate Γ hΓ hRate r t) bound ∧
      ∀ (ψ : Reg), projector P Q horth 0 ψ = ψ → ∀ hn : inner ℂ ψ ψ = 1,
        1 - (multiplicity P Q : ℝ)⁻¹ - bound ≤ physicalTraceDistance
          (pauliPhysicalEnsemble P Q rate Γ hΓ hRate ψ hn t) (nativeGibbs P Q horth hP hQ gap β) := by
  refine ⟨recoveryFailureBound_mono P Q horth hexit (pauli_final_recovery P Q horth hd hr rate Γ hΓ hRate t), ?_⟩
  intro ψ hψ hn
  exact (sub_le_sub_left hexit _).trans
    (pauliPhysicalEnsemble_traceDistance_ge P Q horth hP hQ rate Γ hΓ hRate hd hr ψ hψ hn gap β t)

theorem cssPauliMetropolis_firstExit_le {r : ℕ} (hr : 0 < r) (gap : κZ ⊕ κX → ℝ)
    (J K radius : ℝ) (hJ : 0 ≤ J) (hg : ∀ a, J ≤ gap a) (hK : 0 < K) (hsmall : (r : ℝ) ≤ radius)
    (hx : SmallWeightSoundness P SX radius K) (hz : SmallWeightSoundness Q SZ radius K)
    (Γ : ℝ≥0) (hΓ : 0 < Γ) (β : ℝ) (hβ : 0 ≤ β) (t : ℝ≥0) :
    let energy := cssCosetEnergy P Q horth gap
    let rate := pauliMetropolisRate (I := I) SX SZ energy Γ β
    let hRate := pauliMetropolisRate_le (I := I) SX SZ energy Γ β
    pauliFirstExitProbability (I := I) SX SZ rate Γ hΓ hRate r t ≤
      min 1 ((t : ℝ) * pauliExitCoefficient (Fintype.card I) r Γ β (J / K)) := by
  let energy := cssCosetEnergy P Q horth gap
  let rate := pauliMetropolisRate (I := I) SX SZ energy Γ β
  let hRate := pauliMetropolisRate_le (I := I) SX SZ energy Γ β
  have hwall (e : Ω) (he : cssCosetWeight (I := I) SX SZ e = r) : (J / K) * r ≤ energy e := by
    have h := cssCosetEnergy_confinement P Q horth gap J K radius hJ hg hK hx hz e (by rw [he]; exact hsmall)
    rwa [he] at h
  have h := pauli_firstExit_bound (I := I) SX SZ rate Γ hΓ hRate energy β (J / K) hβ r hr
      (cssCosetEnergy_zero P Q horth gap) hwall (pauliMetropolis_detailed_balance (I := I) SX SZ energy Γ β) t
  simpa only [pauliExitCoefficient, mul_assoc] using h

/-- For Metropolis rates, the finite confinement estimate gives
both channel recovery and a physical trace-distance lower bound. -/
theorem cssPauliMetropolis_storage_and_mixing {d r : ℕ}
    (hd : SemanticStabilizerDistance (binaryCSSSourceValidStabilizerOfParityChecks P Q horth) d)
    (hr : 0 < r) (hdist : 2 * (r - 1) < d) (gap : κZ ⊕ κX → ℝ)
    (J K radius : ℝ) (hJ : 0 ≤ J) (hg : ∀ a, J ≤ gap a) (hK : 0 < K) (hsmall : (r : ℝ) ≤ radius)
    (hx : SmallWeightSoundness P SX radius K) (hz : SmallWeightSoundness Q SZ radius K)
    (Γ : ℝ≥0) (hΓ : 0 < Γ) (β : ℝ) (hβ : 0 ≤ β) (t : ℝ≥0) :
    let energy := cssCosetEnergy P Q horth gap
    let rate := pauliMetropolisRate (I := I) SX SZ energy Γ β
    let hRate := pauliMetropolisRate_le (I := I) SX SZ energy Γ β
    let bound := min 1 ((t : ℝ) * pauliExitCoefficient (Fintype.card I) r Γ β (J / K))
    recoveryFailureBound P Q horth (pauliRecoveredProcess P Q horth rate Γ hΓ hRate r t) bound ∧
      ∀ (ψ : Reg), projector P Q horth 0 ψ = ψ → ∀ hn : inner ℂ ψ ψ = 1,
        1 - (multiplicity P Q : ℝ)⁻¹ - bound ≤ physicalTraceDistance
          (pauliPhysicalEnsemble P Q rate Γ hΓ hRate ψ hn t) (nativeGibbs P Q horth hP hQ gap β) := by
  dsimp only
  exact pauli_storage_and_mixing_of_exit_bound P Q horth hP hQ hd hdist _ Γ hΓ _ gap β t _
    (cssPauliMetropolis_firstExit_le P Q horth hr gap J K radius hJ hg hK hsmall hx hz Γ hΓ β hβ t)

/-- If the exit coefficient is at most `exp (-c*n)`, recovery fails
with weight at most one eighth throughout `t ≤ exp (c*n)/8`.
For a block encoding at least one qubit, the pre-recovery trace
distance in the same interval is at least three eighths. -/
theorem cssPauliMetropolis_exponential_window {d r : ℕ}
    (hd : SemanticStabilizerDistance (binaryCSSSourceValidStabilizerOfParityChecks P Q horth) d)
    (hr : 0 < r) (hdist : 2 * (r - 1) < d) (hk : 2 ≤ multiplicity P Q)
    (gap : κZ ⊕ κX → ℝ) (J K radius : ℝ) (hJ : 0 ≤ J) (hg : ∀ a, J ≤ gap a)
    (hK : 0 < K) (hsmall : (r : ℝ) ≤ radius)
    (hx : SmallWeightSoundness P SX radius K) (hz : SmallWeightSoundness Q SZ radius K)
    (Γ : ℝ≥0) (hΓ : 0 < Γ) (β : ℝ) (hβ : 0 ≤ β) (c : ℝ)
    (hc : pauliExitCoefficient (Fintype.card I) r Γ β (J / K) ≤ Real.exp (-c * Fintype.card I))
    (t : ℝ≥0) (htime : (t : ℝ) ≤ Real.exp (c * Fintype.card I) / 8) :
    let energy := cssCosetEnergy P Q horth gap
    let rate := pauliMetropolisRate (I := I) SX SZ energy Γ β
    let hRate := pauliMetropolisRate_le (I := I) SX SZ energy Γ β
    recoveryFailureBound P Q horth (pauliRecoveredProcess P Q horth rate Γ hΓ hRate r t) (1 / 8) ∧
      ∀ (ψ : Reg), projector P Q horth 0 ψ = ψ → ∀ hn : inner ℂ ψ ψ = 1,
        (3 : ℝ) / 8 ≤ physicalTraceDistance (pauliPhysicalEnsemble P Q rate Γ hΓ hRate ψ hn t)
          (nativeGibbs P Q horth hP hQ gap β) := by
  let energy := cssCosetEnergy P Q horth gap
  let rate := pauliMetropolisRate (I := I) SX SZ energy Γ β
  let hRate := pauliMetropolisRate_le (I := I) SX SZ energy Γ β
  have he := cssPauliMetropolis_firstExit_le P Q horth hr gap J K radius hJ hg hK hsmall hx hz Γ hΓ β hβ t
  have hb : pauliFirstExitProbability (I := I) SX SZ rate Γ hΓ hRate r t ≤ 1 / 8 :=
    he.trans ((min_le_right _ _).trans (pauliExitCoefficient_exponential_time_window
      (Fintype.card I) r Γ β (J / K) c t t.coe_nonneg hc htime))
  refine ⟨recoveryFailureBound_mono P Q horth hb (pauli_final_recovery P Q horth hd hdist rate Γ hΓ hRate t), ?_⟩
  intro ψ hψ hn
  exact pauliPhysicalEnsemble_far_of_small_exit P Q horth hP hQ rate Γ hΓ hRate hd hdist hk ψ hψ hn gap β t hb

end

end QLDPCEncoding
