import QLDPCEncoding.PauliPhysicalMixing

/-!
# A physical mixing-time lower bound from encoded inputs
-/

namespace QLDPCEncoding

open QEC.Coding QEC.Coding.CSSGibbs QEC.Coding.PauliSymplectic QEC.Semantics
open scoped ENNReal NNReal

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
local notation "Ground" => projector P Q horth 0

omit [Nonempty I] in
private theorem exists_normalized_ground : ∃ ψ : Reg, Ground ψ = ψ ∧ inner ℂ ψ ψ = 1 := by
  have hG : Ground ≠ 0 := (projector_ne_zero_iff P Q horth 0).mpr
    ((mem_realizableSyndromes_iff P Q 0).mpr ⟨(LinearMap.range P).zero_mem, (LinearMap.range Q).zero_mem⟩)
  obtain ⟨v, hv⟩ : ∃ v, Ground v ≠ 0 := by
    by_contra! h
    exact hG (LinearMap.ext h)
  let w := Ground v
  let ψ := ((‖w‖⁻¹ : ℝ) : ℂ) • w
  have hw : Ground w = w := by
    exact DFunLike.congr_fun (projector_square P Q horth 0) v
  have hψ : ‖ψ‖ = 1 := by
    rw [show ψ = ((‖w‖⁻¹ : ℝ) : ℂ) • w from rfl, norm_smul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)), inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]
  exact ⟨ψ, by simp only [ψ, map_smul, hw], by norm_num [inner_self_eq_norm_sq_to_K, hψ]⟩

/-- The first time every pure encoded input is within `1/4` of Gibbs.
The value is infinite when there is no such time. Any worst-case mixing
time allowing more initial states is at least this large. -/
def pauliEncodedMixingTime (rate : Ω → Jump → ℝ≥0) (Γ : ℝ≥0) (hΓ : 0 < Γ)
    (hRate : ∀ e j, rate e j ≤ Γ) (gap : κZ ⊕ κX → ℝ) (β : ℝ) : ℝ≥0∞ :=
  sInf {t | ∃ s : ℝ≥0, t = (s : ℝ≥0∞) ∧
    ∀ (ψ : Reg), Ground ψ = ψ → ∀ hn : inner ℂ ψ ψ = 1,
      physicalTraceDistance (pauliPhysicalEnsemble P Q rate Γ hΓ hRate ψ hn s)
        (nativeGibbs P Q horth hP hQ gap β) ≤ 1 / 4}

theorem pauliEncodedMixingTime_ge (rate : Ω → Jump → ℝ≥0) (Γ : ℝ≥0) (hΓ : 0 < Γ)
    (hRate : ∀ e j, rate e j ≤ Γ) (gap : κZ ⊕ κX → ℝ) (β : ℝ) (T : ℝ≥0)
    (hWindow : ∀ t ≤ T, ∀ (ψ : Reg), Ground ψ = ψ → ∀ hn : inner ℂ ψ ψ = 1,
      (3 : ℝ) / 8 ≤ physicalTraceDistance (pauliPhysicalEnsemble P Q rate Γ hΓ hRate ψ hn t)
        (nativeGibbs P Q horth hP hQ gap β)) :
    (T : ℝ≥0∞) ≤ pauliEncodedMixingTime P Q horth hP hQ rate Γ hΓ hRate gap β := by
  apply le_sInf
  rintro _ ⟨t, rfl, ht⟩
  by_contra! h
  have hle : t ≤ T := (ENNReal.coe_lt_coe.mp h).le
  obtain ⟨ψ, hψ, hn⟩ := exists_normalized_ground P Q horth
  linarith only [hWindow t hle ψ hψ hn, ht ψ hψ hn]

end

end QLDPCEncoding
