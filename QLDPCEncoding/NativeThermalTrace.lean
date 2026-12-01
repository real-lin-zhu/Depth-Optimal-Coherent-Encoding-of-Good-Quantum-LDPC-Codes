import QLDPCEncoding.NativeThermalEnergy
import QLDPCEncoding.Thermalization

/-!
# Energy of a state close to the native Gibbs state

The normalized check Hamiltonian is a convex average of orthogonal
projections. The trace-distance tolerance increases the energy bound by
at most the tolerance itself, uniformly in the block length.
-/

namespace QLDPCEncoding

open QEC.Coding QEC.Coding.CSSGibbs QEC.Coding.PauliSymplectic QEC.Semantics

noncomputable section

variable {ι κZ κX : Type} [Fintype ι] [DecidableEq ι]
  [Fintype κZ] [DecidableEq κZ] [Fintype κX] [DecidableEq κX]
variable (P : Bits ι →ₗ[Bit] Bits κZ) (Q : Bits ι →ₗ[Bit] Bits κX)

local notation "Data" => Qubit.QubitRegister ι

def nativeCheckPenalty (a : κZ ⊕ κX) : Operator Data :=
  (1 / 2 : ℂ) • (1 - toQubitOperator (binaryCSSParityCheckGenerators P Q a))

theorem nativeCheckPenalty_isStarProjection (a : κZ ⊕ κX) : IsStarProjection (nativeCheckPenalty P Q a) := by
  let S := toQubitOperator (binaryCSSParityCheckGenerators P Q a)
  have ha : LinearMap.adjoint S = S := row_adjoint P Q a
  have hs : S * S = 1 := by
    have h := toQubitOperator_adjoint_comp_self (binaryCSSParityCheckGenerators P Q a)
    change LinearMap.adjoint S * S = 1 at h
    rwa [ha] at h
  have he : (1 - S) * (1 - S) = (2 : ℂ) • (1 - S) := by
    simp only [sub_mul, mul_sub, one_mul, mul_one, hs]
    module
  rw [isStarProjection_iff']
  constructor
  · change ((1 / 2 : ℂ) • (1 - S)) * ((1 / 2 : ℂ) • (1 - S)) = (1 / 2 : ℂ) • (1 - S)
    simp only [smul_mul_assoc, mul_smul_comm, smul_smul, he]
    norm_num
  · have hS : star S = S := ha
    change star ((1 / 2 : ℂ) • (1 - S)) = (1 / 2 : ℂ) • (1 - S)
    simp only [star_smul, star_sub, star_one, hS, star_div₀, star_ofNat]

theorem nativeHamiltonian_eq_penalty_sum (gap : κZ ⊕ κX → ℝ) :
    nativeHamiltonian P Q gap = ∑ a, (gap a : ℂ) • nativeCheckPenalty P Q a := by
  apply Finset.sum_congr rfl
  intro a _
  simp only [nativeCheckPenalty, smul_smul, div_eq_mul_inv, one_mul]

variable [Nonempty κZ] [Nonempty κX]

theorem nativeNormalized_energy_gap (ρ σ : DensityOperator Data) :
    |(LinearMap.trace ℂ Data (nativeHamiltonian P Q (checkSectorGap 1) * ρ.toOperator)).re -
      (LinearMap.trace ℂ Data (nativeHamiltonian P Q (checkSectorGap 1) * σ.toOperator)).re| ≤
        physicalTraceDistance ρ σ := by
  let gap : κZ ⊕ κX → ℝ := checkSectorGap 1
  have hgap (a : κZ ⊕ κX) : 0 ≤ gap a := by cases a <;> dsimp [gap, checkSectorGap] <;> positivity
  have hs : ∑ a, gap a = 1 := by
    simp only [gap, checkSectorGap, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hZ : (Fintype.card κZ : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    have hX : (Fintype.card κX : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    field_simp <;> ring
  rw [nativeHamiltonian_eq_penalty_sum]
  exact expectation_gap_projection_average (nativeCheckPenalty P Q) (nativeCheckPenalty_isStarProjection P Q)
    gap hgap hs ρ σ

/-- The energy of any preparation is bounded by the exact Gibbs energy
plus its trace-distance tolerance. -/
theorem nativeNormalized_energy_le_of_gibbs_distance
    (horth : ∀ p q, wordPairing (parityCheckRow P p) (parityCheckRow Q q) = 0)
    (hP : Function.Surjective P) (hQ : Function.Surjective Q) (n β η : ℝ)
    (σ : DensityOperator Data)
    (hD : physicalTraceDistance σ (nativeGibbs P Q horth hP hQ (checkSectorGap n) β) ≤ η) :
    (LinearMap.trace ℂ Data (nativeHamiltonian P Q (checkSectorGap 1) * σ.toOperator)).re ≤
      (violationProbability (β * n / (2 * Fintype.card κZ)) +
        violationProbability (β * n / (2 * Fintype.card κX))) / 2 + η := by
  let ρ := nativeGibbs P Q horth hP hQ (checkSectorGap n) β
  have hnear := (le_abs_self _).trans ((nativeNormalized_energy_gap P Q σ ρ).trans hD)
  have henergy := nativeGibbs_normalized_energy P Q horth hP hQ n β
  change (LinearMap.trace ℂ Data (nativeHamiltonian P Q (checkSectorGap 1) * ρ.toOperator)).re = _ at henergy
  linarith only [hnear, henergy]

/-- At a common fixed inverse-temperature threshold, every state within
the stated trace distance has energy below the low-energy cutoff. -/
theorem exists_nativeGibbs_lowEnergy_neighborhood
    (horth : ∀ p q, wordPairing (parityCheckRow P p) (parityCheckRow Q q) = 0)
    (hP : Function.Surjective P) (hQ : Function.Surjective Q) (ε η : ℝ) (hη : η < ε) :
    ∃ β₀ : ℝ, 0 ≤ β₀ ∧ ∀ β ≥ β₀, ∀ n : ℝ, Fintype.card κZ ≤ n → Fintype.card κX ≤ n →
      ∀ σ : DensityOperator Data,
        physicalTraceDistance σ (nativeGibbs P Q horth hP hQ (checkSectorGap n) β) ≤ η →
        (LinearMap.trace ℂ Data (nativeHamiltonian P Q (checkSectorGap 1) * σ.toOperator)).re < ε := by
  obtain ⟨β₀, hβ₀, ht⟩ := exists_nativeThermalThreshold ε η hη
  refine ⟨β₀, hβ₀, fun β hβ n hZ hX σ hD => ?_⟩
  have hp := ht β hβ n (Fintype.card κZ) (Fintype.card κX)
    (by exact_mod_cast Fintype.card_pos) hZ (by exact_mod_cast Fintype.card_pos) hX
  exact (nativeNormalized_energy_le_of_gibbs_distance P Q horth hP hQ n β η σ hD).trans_lt hp

end

end QLDPCEncoding
