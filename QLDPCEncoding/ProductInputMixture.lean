import QLDPCEncoding.ProductInputBasis
import QEC.Semantics.ErrorCorrection.QuditSubsystem

/-!
# Unitary preparation from mixed product inputs
-/

namespace QLDPCEncoding

open QEC.Semantics QEC.Semantics.DensityOperator

noncomputable section

variable {I : Type} [Fintype I] [DecidableEq I] {arity : ℕ}

local notation "Reg" => Qubit.QubitRegister I

/-- Apply the entire unitary circuit to any input state and discard
all wires outside the selected subsystem. -/
def boundedArityCircuitOutputChannel (layers : List (BoundedArityQubitLayer I arity)) (S : FiniteSubsystem I) :
    QuantumChannel Reg S.selectedSystem :=
  let U := boundedArityCircuitUnitary layers
  S.selectedPartialTraceFromRegister.comp (QuantumChannel.unitaryConj ⟨U.toLinearEquiv, U.inner_map_map⟩)

/-- A product density operator is diagonal in a basis formed by
independent single-qubit rotations, with a product of the local
probabilities as its diagonal. This includes deterministic inputs. -/
def IsIndependentQubitInput (ρ : DensityOperator Reg) : Prop :=
  ∃ (prep : BoundedArityQubitLayer I 1) (p : I → Bit → ℝ),
    (∀ i b, 0 ≤ p i b) ∧ (∀ i, ∑ b, p i b = 1) ∧
      ρ.toOperator = ∑ w : Bits I, ((∏ i, p i (w i) : ℝ) : ℂ) •
        (pureDensity (oneQubitProductBasis prep w) (by simp)).toOperator

/-- All choices of pure product inputs are included by choosing
deterministic local probabilities. -/
theorem oneQubitProductBasis_pure_isIndependent (prep : BoundedArityQubitLayer I 1) (w : Bits I) :
    IsIndependentQubitInput (pureDensity (oneQubitProductBasis prep w) (by simp)) := by
  classical
  let p (i : I) (b : Bit) : ℝ := if b = w i then 1 else 0
  have hp (v : Bits I) : (∏ i, p i (v i)) = if v = w then 1 else 0 := by
    by_cases h : v = w
    · simp [p, h]
    · have h' : ∃ i, v i ≠ w i := by
        by_contra! hn
        exact h (funext hn)
      obtain ⟨i, hi⟩ := h'
      rw [if_neg h]
      exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [p, hi])
  refine ⟨prep, p, ?_, fun i => by simp [p], ?_⟩
  · intro i b
    by_cases hb : b = w i <;> simp [p, hb]
  · symm
    calc
      _ = ∑ v : Bits I, if v = w then (pureDensity (oneQubitProductBasis prep w) (by simp)).toOperator else 0 := by
        apply Finset.sum_congr rfl
        intro v _
        rw [hp]
        by_cases hv : v = w <;> simp [hv]
      _ = _ := by simp

private theorem boundedArityOutput_on_basis (input : OrthonormalBasis (Bits I) ℂ Reg)
    (layers : List (BoundedArityQubitLayer I arity)) (S : FiniteSubsystem I) (w : Bits I) :
    ((boundedArityCircuitOutputChannel layers S).mapDensity (pureDensity (input w) (by simp))).toOperator =
      (boundedArityCircuitOutputState (recenteredInputBasis input w) layers S).toOperator := by
  let U := boundedArityCircuitUnitary layers
  let T : UnitaryTransport Reg Reg := ⟨U.toLinearEquiv, U.inner_map_map⟩
  change S.selectedPartialTraceFromRegister (T.conjOperator (InnerProductSpace.rankOne ℂ (input w) (input w)).toLinearMap) = _
  rw [QuditSubsystem.conjOperator_rankOne]
  have he : recenteredInputBasis input w 0 = input w := by simp
  change _ = S.selectedPartialTraceFromRegister
    (InnerProductSpace.rankOne ℂ (U (recenteredInputBasis input w 0)) (U (recenteredInputBasis input w 0))).toLinearMap
  rw [he] <;> rfl

/-- A state of low energy prepared from a density operator diagonal
in the input basis has a low-energy pure branch in that same basis. -/
theorem exists_lowEnergy_basisInput_of_mixture (input : OrthonormalBasis (Bits I) ℂ Reg)
    (layers : List (BoundedArityQubitLayer I arity)) (S : FiniteSubsystem I) (ρ : DensityOperator Reg)
    (p : Bits I → ℝ) (hp : ∀ w, 0 ≤ p w) (hpSum : ∑ w, p w = 1)
    (hρ : ρ.toOperator = ∑ w : Bits I, (p w : ℂ) • (pureDensity (input w) (by simp)).toOperator)
    (A : Operator S.selectedSystem) (ε : ℝ)
    (hE : realExpectation ((boundedArityCircuitOutputChannel layers S).mapDensity ρ) A ≤ ε) :
    ∃ w, realExpectation (boundedArityCircuitOutputState (recenteredInputBasis input w) layers S) A ≤ ε := by
  let Φ := boundedArityCircuitOutputChannel layers S
  let σ (w : Bits I) := boundedArityCircuitOutputState (recenteredInputBasis input w) layers S
  have hσ : (Φ.mapDensity ρ).toOperator = ∑ w, (p w : ℂ) • (σ w).toOperator := by
    change Φ.toLinearMap ρ.toOperator = _
    rw [hρ, map_sum]
    apply Finset.sum_congr rfl
    intro w _
    rw [map_smul]
    exact congrArg ((p w : ℂ) • ·) (boundedArityOutput_on_basis input layers S w)
  have hMean : realExpectation (Φ.mapDensity ρ) A = ∑ w, p w * realExpectation (σ w) A := by
    rw [realExpectation, hσ, Finset.mul_sum, map_sum, Complex.re_sum]
    apply Finset.sum_congr rfl
    intro w _
    rw [mul_smul_comm, map_smul]
    simp [realExpectation, Complex.mul_re]
  by_contra! hAll
  obtain ⟨w, hw⟩ : ∃ w, 0 < p w := by
    by_contra! hNone
    have hu : (∑ w, p w) ≤ 0 := Finset.sum_nonpos (fun w _ => hNone w)
    linarith
  have hStrict : ∑ w, p w * ε < ∑ w, p w * realExpectation (σ w) A :=
    Finset.sum_lt_sum (fun w _ => mul_le_mul_of_nonneg_left (hAll w).le (hp w))
      ⟨w, Finset.mem_univ w, mul_lt_mul_of_pos_left (hAll w) hw⟩
  rw [← Finset.sum_mul, hpSum, one_mul, ← hMean] at hStrict
  exact (not_lt_of_ge hE) hStrict

theorem exists_lowEnergy_productWord_of_independentInput
    (layers : List (BoundedArityQubitLayer I arity)) (S : FiniteSubsystem I)
    (ρ : DensityOperator Reg) (hρ : IsIndependentQubitInput ρ) (A : Operator S.selectedSystem) (ε : ℝ)
    (hE : realExpectation ((boundedArityCircuitOutputChannel layers S).mapDensity ρ) A ≤ ε) :
    ∃ (prep : BoundedArityQubitLayer I 1) (w : Bits I),
      realExpectation (boundedArityCircuitOutputState (recenteredInputBasis (oneQubitProductBasis prep) w) layers S) A ≤ ε := by
  obtain ⟨prep, p, hp, hsum, hOp⟩ := hρ
  have hTotal : ∑ w : Bits I, ∏ i, p i (w i) = 1 := by
    rw [← Fintype.prod_sum]
    simp only [hsum, Finset.prod_const_one]
  obtain ⟨w, hw⟩ := exists_lowEnergy_basisInput_of_mixture (oneQubitProductBasis prep) layers S ρ
    (fun w => ∏ i, p i (w i)) (fun _ => Finset.prod_nonneg (fun i _ => hp i _)) hTotal hOp A ε hE
  exact ⟨prep, w, hw⟩

end

end QLDPCEncoding
