import QLDPCEncoding.PauliDiamondDistance
import QLDPCEncoding.PauliDynamicSeparation

/-!
# Storage and physical mixing for reversible Pauli dynamics
-/

namespace QLDPCEncoding

open QEC.Coding QEC.Coding.CSSGibbs QEC.Coding.PauliSymplectic QEC.Coding.StabilizerCode QEC.Semantics
open scoped NNReal

noncomputable section

variable {I κZ κX : Type} [Fintype I] [DecidableEq I] [Nonempty I]
  [Fintype κZ] [Fintype κX] [DecidableEq κZ] [DecidableEq κX]
  (P : Bits I →ₗ[Bit] Bits κZ) (Q : Bits I →ₗ[Bit] Bits κX)
  (horth : ∀ p q, wordPairing (parityCheckRow P p) (parityCheckRow Q q) = 0)
  (hP : Function.Surjective P) (hQ : Function.Surjective Q)

local notation "SX" => LinearCode.carrier (parityCheckRowCode (ι := I) Q)
local notation "SZ" => LinearCode.carrier (parityCheckRowCode (ι := I) P)
local notation "Ω" => CSSPauliCoset (I := I) SX SZ
local notation "Reg" => Qubit.QubitRegister I
local notation "Jump" => I × NonidentityPauli

/-- Detailed balance for the physical rates between cosets. The common
partition factor cancels from the balance equations. -/
def PauliDetailedBalance (rate : Ω → Jump → ℝ≥0) (energy : Ω → ℝ) (β : ℝ) : Prop :=
  ∀ e f, Real.exp (-β * energy e) * pauliJumpRate SX SZ rate e f =
    Real.exp (-β * energy f) * pauliJumpRate SX SZ rate f e

omit [Nonempty I] [DecidableEq κZ] [DecidableEq κX] in
theorem pauliMetropolis_hasDetailedBalance (energy : Ω → ℝ) (Γ : ℝ≥0) (β : ℝ) :
    PauliDetailedBalance P Q (pauliMetropolisRate SX SZ energy Γ β) energy β :=
  pauliJumpRate_balance SX SZ _ _ (pauliMetropolis_detailed_balance SX SZ energy Γ β)

omit [DecidableEq κZ] [DecidableEq κX] in
/-- Linear confinement gives the manuscript's failure coefficient for
any reversible choice of the bounded single-site rates. -/
theorem cssPauli_firstExit_le_of_reversible {r : ℕ} (hr : 0 < r) (gap : κZ ⊕ κX → ℝ)
    (J K radius : ℝ) (hJ : 0 ≤ J) (hg : ∀ a, J ≤ gap a) (hK : 0 < K) (hsmall : (r : ℝ) ≤ radius)
    (hx : SmallWeightSoundness P SX radius K) (hz : SmallWeightSoundness Q SZ radius K)
    (rate : Ω → Jump → ℝ≥0) (Γ : ℝ≥0) (hΓ : 0 < Γ) (hRate : ∀ e j, rate e j ≤ Γ)
    (β : ℝ) (hβ : 0 ≤ β) (hBal : PauliDetailedBalance P Q rate (cssCosetEnergy P Q horth gap) β) (t : ℝ≥0) :
    pauliFirstExitProbability (I := I) SX SZ rate Γ hΓ hRate r t ≤
      min 1 ((t : ℝ) * pauliExitCoefficient (Fintype.card I) r Γ β (J / K)) := by
  let energy := cssCosetEnergy P Q horth gap
  have hwall (e : Ω) (he : cssCosetWeight (I := I) SX SZ e = r) : (J / K) * r ≤ energy e := by
    have h := cssCosetEnergy_confinement P Q horth gap J K radius hJ hg hK hx hz e (by rw [he]; exact hsmall)
    rwa [he] at h
  exact pauli_firstExit_bound_of_reversible SX SZ rate Γ hΓ hRate energy β (J / K) hβ r hr
    (cssCosetEnergy_zero P Q horth gap) hwall hBal t

/-- The recovered process has the identity component, the half diamond
bound on the code, and the physical trace-distance lower bound. -/
theorem cssPauli_storage_and_mixing_diamond {d r : ℕ}
    (hd : SemanticStabilizerDistance (binaryCSSSourceValidStabilizerOfParityChecks P Q horth) d)
    (hr : 0 < r) (hdist : 2 * (r - 1) < d) (gap : κZ ⊕ κX → ℝ)
    (J K radius : ℝ) (hJ : 0 ≤ J) (hg : ∀ a, J ≤ gap a) (hK : 0 < K) (hsmall : (r : ℝ) ≤ radius)
    (hx : SmallWeightSoundness P SX radius K) (hz : SmallWeightSoundness Q SZ radius K)
    (rate : Ω → Jump → ℝ≥0) (Γ : ℝ≥0) (hΓ : 0 < Γ) (hRate : ∀ e j, rate e j ≤ Γ)
    (β : ℝ) (hβ : 0 ≤ β) (hBal : PauliDetailedBalance P Q rate (cssCosetEnergy P Q horth gap) β) (t : ℝ≥0) :
    let bound := min 1 ((t : ℝ) * pauliExitCoefficient (Fintype.card I) r Γ β (J / K))
    let F := pauliRecoveredProcess P Q horth rate Γ hΓ hRate r t
    recoveryFailureBound P Q horth F bound ∧
      halfDiamondDistanceOn (projector P Q horth 0) F.toLinearMap LinearMap.id ≤ bound ∧
      ∀ (ψ : Reg), projector P Q horth 0 ψ = ψ → ∀ hn : inner ℂ ψ ψ = 1,
        1 - (multiplicity P Q : ℝ)⁻¹ - bound ≤ physicalTraceDistance
          (pauliPhysicalEnsemble P Q rate Γ hΓ hRate ψ hn t) (nativeGibbs P Q horth hP hQ gap β) := by
  obtain ⟨hR, hD⟩ := pauli_storage_and_mixing_of_exit_bound P Q horth hP hQ hd hdist rate Γ hΓ hRate gap β t _
    (cssPauli_firstExit_le_of_reversible P Q horth hr gap J K radius hJ hg hK hsmall hx hz rate Γ hΓ hRate β hβ hBal t)
  exact ⟨hR, recoveryFailureBound_halfDiamondDistance_le P Q horth hR, hD⟩

/-- Uniform failure and trace-distance bounds throughout the storage
window at an exponentially small exit coefficient. -/
theorem cssPauli_exponential_window {d r : ℕ}
    (hd : SemanticStabilizerDistance (binaryCSSSourceValidStabilizerOfParityChecks P Q horth) d)
    (hr : 0 < r) (hdist : 2 * (r - 1) < d) (hk : 2 ≤ multiplicity P Q)
    (gap : κZ ⊕ κX → ℝ) (J K radius : ℝ) (hJ : 0 ≤ J) (hg : ∀ a, J ≤ gap a)
    (hK : 0 < K) (hsmall : (r : ℝ) ≤ radius)
    (hx : SmallWeightSoundness P SX radius K) (hz : SmallWeightSoundness Q SZ radius K)
    (rate : Ω → Jump → ℝ≥0) (Γ : ℝ≥0) (hΓ : 0 < Γ) (hRate : ∀ e j, rate e j ≤ Γ)
    (β : ℝ) (hβ : 0 ≤ β) (hBal : PauliDetailedBalance P Q rate (cssCosetEnergy P Q horth gap) β) (c : ℝ)
    (hc : pauliExitCoefficient (Fintype.card I) r Γ β (J / K) ≤ Real.exp (-c * Fintype.card I))
    (t : ℝ≥0) (htime : (t : ℝ) ≤ Real.exp (c * Fintype.card I) / 8) :
    let F := pauliRecoveredProcess P Q horth rate Γ hΓ hRate r t
    recoveryFailureBound P Q horth F (1 / 8) ∧
      halfDiamondDistanceOn (projector P Q horth 0) F.toLinearMap LinearMap.id ≤ 1 / 8 ∧
      ∀ (ψ : Reg), projector P Q horth 0 ψ = ψ → ∀ hn : inner ℂ ψ ψ = 1,
        (3 : ℝ) / 8 ≤ physicalTraceDistance (pauliPhysicalEnsemble P Q rate Γ hΓ hRate ψ hn t)
          (nativeGibbs P Q horth hP hQ gap β) := by
  obtain ⟨hR, hDiamond, hD⟩ := cssPauli_storage_and_mixing_diamond P Q horth hP hQ hd hr hdist
    gap J K radius hJ hg hK hsmall hx hz rate Γ hΓ hRate β hβ hBal t
  have hProb := (min_le_right 1 _).trans (pauliExitCoefficient_exponential_time_window
    (Fintype.card I) r Γ β (J / K) c t t.coe_nonneg hc htime)
  have hk' : (2 : ℝ) ≤ multiplicity P Q := by exact_mod_cast hk
  have hdim : (multiplicity P Q : ℝ)⁻¹ ≤ (2 : ℝ)⁻¹ := (inv_le_inv₀ (by positivity) (by norm_num)).mpr hk'
  refine ⟨recoveryFailureBound_mono P Q horth hProb hR, hDiamond.trans hProb, fun ψ hψ hn => ?_⟩
  exact (show (3 : ℝ) / 8 ≤ _ from (by linarith only [hProb, hdim])).trans (hD ψ hψ hn)

end

end QLDPCEncoding
