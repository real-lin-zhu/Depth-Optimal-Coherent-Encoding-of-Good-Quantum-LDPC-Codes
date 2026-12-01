import QLDPCEncoding.PauliCosetBoundary
import QLDPCEncoding.UniformizedFirstExit

/-!
# Single-site Pauli jump dynamics

The process is on the physical stabilizer quotient. All labelled
single-site rates contribute, even when distinct Paulis have the same
effect in the quotient. The Poisson clock has rate `3nΓ`.
-/

namespace QLDPCEncoding

open QEC.Coding.PauliSymplectic
open scoped NNReal

noncomputable section

variable {I : Type} [Fintype I] [DecidableEq I]
variable (SX SZ : Submodule Bit (Bits I))

local notation "Ω" => CSSPauliCoset SX SZ
local notation "Jump" => I × NonidentityPauli

local instance pauliJumpQuotientDecidableEq : DecidableEq Ω := Classical.decEq _

def applyPauliJump (e : Ω) (j : Jump) : Ω := e + (SX.prod SZ).mkQ (singleSitePauli j)

@[simp] theorem applyPauliJump_twice (e : Ω) (j : Jump) :
    applyPauliJump SX SZ (applyPauliJump SX SZ e j) j = e := by
  rw [applyPauliJump, applyPauliJump, add_assoc, ← map_add, binary_add_self, map_zero, add_zero]

def pauliJumpRate (rate : Ω → Jump → ℝ≥0) (e f : Ω) : ℝ :=
  ∑ j : Jump, if applyPauliJump SX SZ e j = f then (rate e j : ℝ) else 0

/-- The aggregate rates respect detailed balance when the paired rates
for each involutive Pauli move respect it. -/
theorem pauliJumpRate_balance (rate : Ω → Jump → ℝ≥0) (π : Ω → ℝ)
    (hb : ∀ e j, π e * rate e j = π (applyPauliJump SX SZ e j) * rate (applyPauliJump SX SZ e j) j) :
    ∀ e f, π e * pauliJumpRate SX SZ rate e f = π f * pauliJumpRate SX SZ rate f e := by
  intro e f
  simp only [pauliJumpRate, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  by_cases h : applyPauliJump SX SZ e j = f
  · have h' : applyPauliJump SX SZ f j = e := by rw [← h, applyPauliJump_twice]
    simpa only [h, h', if_true] using hb e j
  · have h' : applyPauliJump SX SZ f j ≠ e := by
      intro he
      exact h (by rw [← he, applyPauliJump_twice])
    simp only [h, h', if_false, mul_zero]

variable [Nonempty I]

def boundedPauliJumpRates (rate : Ω → Jump → ℝ≥0) (Γ : ℝ≥0) (hΓ : 0 < Γ)
    (hRate : ∀ e j, rate e j ≤ Γ) : FiniteJumpRates Ω where
  rate := pauliJumpRate SX SZ rate
  nonneg e f := by
    apply Finset.sum_nonneg
    intro j _
    split <;> positivity
  clock := 3 * Fintype.card I * Γ
  clock_pos := mul_pos (mul_pos (by norm_num) (by exact_mod_cast Fintype.card_pos)) hΓ
  rowBound e := by
    simp only [pauliJumpRate]
    rw [Finset.sum_comm]
    have h (j : Jump) : (∑ f : Ω, if applyPauliJump SX SZ e j = f then (rate e j : ℝ) else 0) = rate e j := by
      rw [Finset.sum_eq_single (applyPauliJump SX SZ e j)]
      · simp
      · intro f _ hf
        simp [Ne.symm hf]
      · simp
    simp only [h, NNReal.coe_mul, NNReal.coe_natCast, NNReal.coe_ofNat]
    calc
      _ ≤ ∑ _j : Jump, (Γ : ℝ) := Finset.sum_le_sum fun j _ => hRate e j
      _ = _ := by
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_prod, card_nonidentityPauli,
          Nat.cast_mul, Nat.cast_ofNat]
        ring

def pauliCorrectableBall (r : ℕ) : Finset Ω := Finset.univ.filter fun e => cssCosetWeight SX SZ e < r

def pauliBoundary (r : ℕ) : Finset Ω := Finset.univ.filter fun e => cssCosetWeight SX SZ e = r

def pauliFirstExitProbability (rate : Ω → Jump → ℝ≥0) (Γ : ℝ≥0) (hΓ : 0 < Γ)
    (hRate : ∀ e j, rate e j ≤ Γ) (r : ℕ) (t : ℝ≥0) : ℝ :=
  (boundedPauliJumpRates SX SZ rate Γ hΓ hRate).firstExit (pauliCorrectableBall SX SZ r) 0 t

def pauliPositionProbability (rate : Ω → Jump → ℝ≥0) (Γ : ℝ≥0) (hΓ : 0 < Γ)
    (hRate : ∀ e j, rate e j ≤ Γ) (t : ℝ≥0) (e : Ω) : ℝ :=
  let Q := boundedPauliJumpRates SX SZ rate Γ hΓ hRate
  Q.kernel.poissonPosition 0 (Q.clock * t) e

theorem pauliPositionProbability_nonneg (rate : Ω → Jump → ℝ≥0) (Γ : ℝ≥0) (hΓ : 0 < Γ)
    (hRate : ∀ e j, rate e j ≤ Γ) (t : ℝ≥0) (e : Ω) :
    0 ≤ pauliPositionProbability SX SZ rate Γ hΓ hRate t e :=
  FiniteTransitionKernel.poissonPosition_nonneg _ _ _ _

theorem pauliPositionProbability_sum_one (rate : Ω → Jump → ℝ≥0) (Γ : ℝ≥0) (hΓ : 0 < Γ)
    (hRate : ∀ e j, rate e j ≤ Γ) (t : ℝ≥0) :
    ∑ e, pauliPositionProbability SX SZ rate Γ hΓ hRate t e = 1 :=
  FiniteTransitionKernel.poissonPosition_sum_one _ _ _

theorem pauliPositionProbability_ball_ge (rate : Ω → Jump → ℝ≥0) (Γ : ℝ≥0) (hΓ : 0 < Γ)
    (hRate : ∀ e j, rate e j ≤ Γ) (r : ℕ) (t : ℝ≥0) :
    1 - pauliFirstExitProbability SX SZ rate Γ hΓ hRate r t ≤
      ∑ e ∈ pauliCorrectableBall SX SZ r, pauliPositionProbability SX SZ rate Γ hΓ hRate t e :=
  FiniteTransitionKernel.poissonPosition_ball_ge _ _ _ _

theorem pauliBoundary_card_le (r : ℕ) : (pauliBoundary SX SZ r).card ≤ 3 ^ r * (Fintype.card I).choose r := by
  have h : (pauliBoundary SX SZ r) ≃ {e : Ω // cssCosetWeight SX SZ e = r} :=
    Equiv.subtypeEquivRight (fun _ => by simp [pauliBoundary])
  rw [← Fintype.card_coe, ← Nat.card_eq_fintype_card, Nat.card_congr h]
  exact cssCosetBoundary_card_le SX SZ r

/-- Finite first-exit bound assuming detailed balance of the aggregate
rates between quotient classes. -/
theorem pauli_firstExit_bound_of_reversible (rate : Ω → Jump → ℝ≥0) (Γ : ℝ≥0) (hΓ : 0 < Γ)
    (hRate : ∀ e j, rate e j ≤ Γ)
    (energy : Ω → ℝ) (β κ : ℝ) (hβ : 0 ≤ β) (r : ℕ) (hr : 0 < r) (hzero : energy 0 = 0)
    (hconf : ∀ e, cssCosetWeight SX SZ e = r → κ * (r : ℝ) ≤ energy e)
    (hbal : ∀ e f, Real.exp (-β * energy e) * pauliJumpRate SX SZ rate e f =
      Real.exp (-β * energy f) * pauliJumpRate SX SZ rate f e)
    (t : ℝ≥0) :
    pauliFirstExitProbability SX SZ rate Γ hΓ hRate r t ≤
      min 1 ((t : ℝ) * ((3 * Fintype.card I * (Γ : ℝ)) * (3 ^ r * (Fintype.card I).choose r) *
        Real.exp (-β * κ * r))) := by
  let Q := boundedPauliJumpRates SX SZ rate Γ hΓ hRate
  let ball := pauliCorrectableBall SX SZ r
  let boundary := pauliBoundary SX SZ r
  let π := fun e => Real.exp (-β * energy e)
  have hz : cssCosetWeight SX SZ 0 = 0 := by
    apply Nat.eq_zero_of_le_zero
    have h := cssCosetWeight_mk_le SX SZ (0 : Bits I × Bits I)
    rw [map_zero] at h
    change cssCosetWeight SX SZ 0 ≤ weight (binaryOne (ι := I)) at h
    simpa only [weight_binaryOne] using h
  have hmem : (0 : Ω) ∈ ball := by simp [ball, pauliCorrectableBall, hz, hr]
  have hdis : Disjoint ball boundary := by
    apply Finset.disjoint_left.mpr
    intro e he hf
    have ha : cssCosetWeight SX SZ e < r := (Finset.mem_filter.mp he).2
    have hb : cssCosetWeight SX SZ e = r := (Finset.mem_filter.mp hf).2
    omega
  have hj (e : Ω) (he : e ∈ ball) (f : Ω) (hf : f ∉ ball) (hb : f ∉ boundary) : Q.rate e f = 0 := by
    have he' : cssCosetWeight SX SZ e < r := (Finset.mem_filter.mp he).2
    have hf' : ¬cssCosetWeight SX SZ f < r := fun h => hf (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
    have hb' : cssCosetWeight SX SZ f ≠ r := fun h => hb (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
    change pauliJumpRate SX SZ rate e f = 0
    apply Finset.sum_eq_zero
    intro j _
    apply if_neg
    intro h
    have hw := (cssCosetWeight_singleJump SX SZ e (singleSitePauli j) (singleSitePauli_weight_le j)).1
    change cssCosetWeight SX SZ (applyPauliJump SX SZ e j) ≤ cssCosetWeight SX SZ e + 1 at hw
    rw [h] at hw
    omega
  have hE (e : Ω) (he : e ∈ boundary) : π e / π 0 ≤ Real.exp (-β * κ * r) := by
    have hw : cssCosetWeight SX SZ e = r := (Finset.mem_filter.mp he).2
    change Real.exp (-β * energy e) / Real.exp (-β * energy 0) ≤ _
    rw [hzero, mul_zero, Real.exp_zero, div_one, Real.exp_le_exp]
    simpa only [mul_assoc] using mul_le_mul_of_nonpos_left (hconf e hw) (neg_nonpos.mpr hβ)
  have h := Q.firstExit_le ball boundary hdis hj π 0 hmem (Real.exp_pos _) (fun _ => (Real.exp_pos _).le)
    hbal _ hE t
  refine h.trans (min_le_min_left _ ?_)
  have hc : (boundary.card : ℝ) ≤ (3 ^ r * (Fintype.card I).choose r : ℕ) := by
    exact_mod_cast pauliBoundary_card_le SX SZ r
  have hclock : (Q.clock : ℝ) = 3 * Fintype.card I * (Γ : ℝ) := by simp [Q, boundedPauliJumpRates]
  rw [hclock]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (by exact_mod_cast hc) (by positivity)) (Real.exp_pos _).le) t.coe_nonneg

/-- Detailed balance for paired labelled jumps implies the same bound. -/
theorem pauli_firstExit_bound (rate : Ω → Jump → ℝ≥0) (Γ : ℝ≥0) (hΓ : 0 < Γ)
    (hRate : ∀ e j, rate e j ≤ Γ)
    (energy : Ω → ℝ) (β κ : ℝ) (hβ : 0 ≤ β) (r : ℕ) (hr : 0 < r) (hzero : energy 0 = 0)
    (hconf : ∀ e, cssCosetWeight SX SZ e = r → κ * (r : ℝ) ≤ energy e)
    (hbal : ∀ e j, let f := applyPauliJump SX SZ e j
      Real.exp (-β * energy e) * rate e j = Real.exp (-β * energy f) * rate f j)
    (t : ℝ≥0) :
    pauliFirstExitProbability SX SZ rate Γ hΓ hRate r t ≤
      min 1 ((t : ℝ) * ((3 * Fintype.card I * (Γ : ℝ)) * (3 ^ r * (Fintype.card I).choose r) *
        Real.exp (-β * κ * r))) :=
  pauli_firstExit_bound_of_reversible SX SZ rate Γ hΓ hRate energy β κ hβ r hr hzero hconf
    (pauliJumpRate_balance SX SZ rate _ hbal) t

end

end QLDPCEncoding
