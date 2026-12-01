import QLDPCEncoding.CorrectablePauliRecovery
import QLDPCEncoding.PauliJumpDynamics

/-!
# Recovered channel for the finite Pauli process

The recovery is applied to a random translated input. Conditional on a
correctable class, it is the identity on every operator supported on the
ground space. The same channel decomposition holds entrywise for all
finite reference registers.
-/

namespace QLDPCEncoding

open QEC.Coding QEC.Coding.CSSGibbs QEC.Coding.PauliSymplectic QEC.Coding.StabilizerCode QEC.Semantics
open scoped NNReal

noncomputable section

section KrausMixture

variable {H ε ι : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteQuantumSystem H]
  [Fintype ε] [Fintype ι]

private def mixtureKraus (F : ε → FiniteKrausFamily ι H H) (p : ε → ℝ) :
    FiniteKrausFamily (ε × ι) H H :=
  (⟨fun i => (F i.1).operator i.2⟩ : FiniteKrausFamily (ε × ι) H H).scale
    (fun i => (Real.sqrt (p i.1) : ℂ))

private theorem amplitude_square {p : ℝ} (hp : 0 ≤ p) :
    star (Real.sqrt p : ℂ) * (Real.sqrt p : ℂ) = (p : ℂ) := by
  change (starRingEnd ℂ) (Real.sqrt p : ℂ) * (Real.sqrt p : ℂ) = _
  rw [Complex.conj_ofReal, ← Complex.ofReal_mul, Real.mul_self_sqrt hp]

private theorem mixtureKraus_complete (F : ε → FiniteKrausFamily ι H H) (p : ε → ℝ)
    (hF : ∀ e, (F e).Complete) (hp : ∀ e, 0 ≤ p e) (hs : ∑ e, p e = 1) :
    (mixtureKraus F p).Complete := by
  classical
  unfold mixtureKraus
  apply FiniteKrausFamily.scale_complete_of_adjoint_square_sum
  simp only [Fintype.sum_prod_type, amplitude_square (hp _)]
  calc
    _ = ∑ e, (p e : ℂ) • (1 : Operator H) := by
      apply Finset.sum_congr rfl
      intro e _
      change (∑ i, (p e : ℂ) • (LinearMap.adjoint ((F e).operator i)).comp ((F e).operator i)) = _
      rw [← Finset.smul_sum, show (∑ i, (LinearMap.adjoint ((F e).operator i)).comp ((F e).operator i)) = 1 from hF e]
    _ = _ := by rw [← Finset.sum_smul, ← Complex.ofReal_sum, hs, Complex.ofReal_one, one_smul]

private theorem mixtureKraus_apply (F : ε → FiniteKrausFamily ι H H) (p : ε → ℝ)
    (hp : ∀ e, 0 ≤ p e) (A : Operator H) :
    (mixtureKraus F p).inducedMap A = ∑ e, (p e : ℂ) • (F e).inducedMap A := by
  classical
  simp only [mixtureKraus, FiniteKrausFamily.inducedMap_apply, FiniteKrausFamily.scale_operator,
    Fintype.sum_prod_type, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro e _
  apply Finset.sum_congr rfl
  intro i _
  let B := (F e).operator i
  let a : ℂ := Real.sqrt (p e)
  change (a • B).comp (A.comp (LinearMap.adjoint (a • B))) =
    (p e : ℂ) • (B.comp (A.comp (LinearMap.adjoint B)))
  have hAdj : LinearMap.adjoint (a • B) = star a • LinearMap.adjoint B :=
    map_smulₛₗ (LinearMap.adjoint : Operator H ≃ₗ⋆[ℂ] Operator H) a B
  rw [hAdj]
  ext x
  simp only [LinearMap.comp_apply, LinearMap.smul_apply, map_smul, smul_smul]
  rw [show star a * a = (p e : ℂ) from amplitude_square (hp e)]

end KrausMixture

variable {I κZ κX : Type} [Fintype I] [DecidableEq I]
  [Fintype κZ] [Fintype κX] [DecidableEq κZ] [DecidableEq κX]
variable (P : Bits I →ₗ[Bit] Bits κZ) (Q : Bits I →ₗ[Bit] Bits κX)
variable (horth : ∀ p q, wordPairing (parityCheckRow P p) (parityCheckRow Q q) = 0)

local notation "SX" => LinearCode.carrier (parityCheckRowCode (ι := I) Q)
local notation "SZ" => LinearCode.carrier (parityCheckRowCode (ι := I) P)
local notation "Ω" => CSSPauliCoset (I := I) SX SZ
local notation "Reg" => Qubit.QubitRegister I
local notation "Syn" => Bits (κZ ⊕ κX)
local notation "Ground" => projector P Q horth 0

private def classRecoveryKraus (r : ℕ) (e : Ω) : FiniteKrausFamily Syn Reg Reg where
  operator s := (correctableRecoveryBranch P Q horth r s).comp
    (toHermitianQubitOperator (minimalClassPauli P Q e))

private theorem classRecoveryKraus_complete (r : ℕ) (e : Ω) :
    (classRecoveryKraus P Q horth r e).Complete := by
  classical
  let B := correctableRecoveryBranch P Q horth r
  let U := toHermitianQubitOperator (minimalClassPauli P Q e)
  have hU : LinearMap.adjoint U = U := adjoint_toHermitianQubitOperator_eq_self _
  have hAdj (s : Syn) : LinearMap.adjoint (B s * U) = U * LinearMap.adjoint (B s) := by
    change LinearMap.adjoint ((B s).comp U) = U.comp (LinearMap.adjoint (B s))
    rw [LinearMap.adjoint_comp, hU]
  have hB : (∑ s : Syn, LinearMap.adjoint (B s) * B s) = 1 :=
    correctableRecoveryFamily_complete P Q horth r
  change (∑ s : Syn, LinearMap.adjoint (B s * U) * (B s * U)) = 1
  calc
    _ = ∑ s : Syn, (U * (LinearMap.adjoint (B s) * B s)) * U := by
      apply Finset.sum_congr rfl
      intro s _
      rw [hAdj]
      simp only [mul_assoc]
    _ = 1 := by
      rw [← Finset.sum_mul, ← Finset.mul_sum, hB, mul_one]
      exact toHermitianQubitOperator_square _

private theorem classRecoveryKraus_exact {d r : ℕ}
    (hd : SemanticStabilizerDistance (binaryCSSSourceValidStabilizerOfParityChecks P Q horth) d)
    (hr : 2 * r < d) (e : Ω) (he : cssCosetWeight (I := I) SX SZ e ≤ r)
    (A : Operator Reg) (hA : (Ground).comp (A.comp Ground) = A) :
    (classRecoveryKraus P Q horth r e).inducedMap A = A := by
  classical
  let T := (classRecoveryKraus P Q horth r e).operator
  let σ := cssCosetSyndrome P Q horth e
  have hterm (s : Syn) : (T s).comp (A.comp (LinearMap.adjoint (T s))) = if s = σ then A else 0 := by
    have hbranch : (T s).comp Ground = if s = σ then Ground else 0 := by
      change ((correctableRecoveryBranch P Q horth r s).comp
        (toHermitianQubitOperator (minimalClassPauli P Q e))).comp Ground = _
      rw [LinearMap.comp_assoc]
      exact correctableRecoveryBranch_ground_operator P Q horth hd hr e he s
    calc
      _ = (T s).comp (((Ground).comp (A.comp Ground)).comp (LinearMap.adjoint (T s))) := by rw [hA]
      _ = ((T s).comp Ground).comp (A.comp (LinearMap.adjoint ((T s).comp Ground))) := by
        rw [LinearMap.adjoint_comp, projector_adjoint]
        simp only [LinearMap.comp_assoc]
      _ = _ := by
        rw [hbranch]
        by_cases hs : s = σ <;> simp only [hs, if_true, if_false, projector_adjoint, hA,
          LinearMap.zero_comp, LinearMap.comp_zero]
  simp only [FiniteKrausFamily.inducedMap_apply]
  change (∑ s : Syn, (T s).comp (A.comp (LinearMap.adjoint (T s)))) = A
  simp [hterm]

/-- Average the physical error followed by the fixed syndrome recovery
to obtain a single completely positive trace-preserving map. -/
def pauliRecoveredEnsemble (r : ℕ) (p : Ω → ℝ) (hp : ∀ e, 0 ≤ p e) (hs : ∑ e, p e = 1) :
    QuantumChannel Reg Reg :=
  (mixtureKraus (classRecoveryKraus P Q horth r) p).toQuantumChannel
    (mixtureKraus_complete _ p (classRecoveryKraus_complete P Q horth r) hp hs)

theorem pauliRecoveredEnsemble_apply (r : ℕ) (p : Ω → ℝ) (hp : ∀ e, 0 ≤ p e) (hs : ∑ e, p e = 1)
    (A : Operator Reg) :
    pauliRecoveredEnsemble P Q horth r p hp hs A =
      ∑ e, (p e : ℂ) • (classRecoveryKraus P Q horth r e).inducedMap A :=
  mixtureKraus_apply _ _ hp A

/-- On the code, the averaged channel is a mixture of identity and a
fixed failure channel. The identity component includes all classes
inside the correctable ball. -/
theorem pauliRecoveredEnsemble_failure_channel {d r : ℕ}
    (hd : SemanticStabilizerDistance (binaryCSSSourceValidStabilizerOfParityChecks P Q horth) d)
    (hr : 2 * (r - 1) < d) (p : Ω → ℝ) (hp : ∀ e, 0 ≤ p e) (hs : ∑ e, p e = 1) :
    ∃ (failure : ℝ) (bad : QuantumChannel Reg Reg),
      0 ≤ failure ∧ failure = 1 - ∑ e ∈ pauliCorrectableBall (I := I) SX SZ r, p e ∧
      ∀ A : Operator Reg, (Ground).comp (A.comp Ground) = A →
        pauliRecoveredEnsemble P Q horth (r - 1) p hp hs A =
          ((1 - failure : ℝ) : ℂ) • A + (failure : ℂ) • bad A := by
  classical
  let ball := pauliCorrectableBall (I := I) SX SZ r
  let w (e : Ω) := if e ∈ ball then 0 else p e
  let f := ∑ e, w e
  let k := r - 1
  have hw (e : Ω) : 0 ≤ w e := by unfold w; split <;> simp [hp]
  have hf : 0 ≤ f := Finset.sum_nonneg fun e _ => hw e
  have hsplit (e : Ω) : p e = (if e ∈ ball then p e else 0) + w e := by
    by_cases he : e ∈ ball <;> simp [w, he]
  have htotal : (∑ e ∈ ball, p e) + f = 1 := by
    have hball : (∑ e, if e ∈ ball then p e else 0) = ∑ e ∈ ball, p e := by
      rw [← Finset.sum_filter]
      congr 1
      ext e
      simp
    rw [← hball, ← hs, show f = ∑ e, w e from rfl, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun e _ => (hsplit e).symm
  have hgood : (∑ e ∈ ball, p e) = 1 - f := by linarith only [htotal]
  have hfEq : f = 1 - ∑ e ∈ ball, p e := by linarith only [htotal]
  have happly (A : Operator Reg) (hA : (Ground).comp (A.comp Ground) = A) :
      pauliRecoveredEnsemble P Q horth k p hp hs A =
        ((1 - f : ℝ) : ℂ) • A + ∑ e, (w e : ℂ) • (classRecoveryKraus P Q horth k e).inducedMap A := by
    let F (e : Ω) := (classRecoveryKraus P Q horth k e).inducedMap A
    rw [pauliRecoveredEnsemble_apply]
    have hball : (∑ e ∈ ball, (p e : ℂ) • F e) = ((1 - f : ℝ) : ℂ) • A := by
      calc
        _ = ∑ e ∈ ball, (p e : ℂ) • A := by
          apply Finset.sum_congr rfl
          intro e he
          have he' : cssCosetWeight (I := I) SX SZ e < r := (Finset.mem_filter.mp he).2
          rw [show F e = A from classRecoveryKraus_exact P Q horth hd hr e (by omega) A hA]
        _ = _ := by rw [← Finset.sum_smul, ← Complex.ofReal_sum, hgood]
    have hbFilter : (∑ e ∈ ball, (p e : ℂ) • F e) =
        ∑ e, if e ∈ ball then (p e : ℂ) • F e else 0 := by
      rw [← Finset.sum_filter]
      congr 1
      ext e
      simp
    rw [← hball, hbFilter, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro e _
    by_cases he : e ∈ ball <;> simp [F, w, he]
  by_cases hf' : f = 0
  · refine ⟨f, QuantumChannel.id Reg, hf, hfEq, ?_⟩
    intro A hA
    have hzero (e : Ω) : w e = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun e _ => hw e)).mp hf' e (Finset.mem_univ e)
    simpa only [hf', hzero, Complex.ofReal_zero, zero_smul, Finset.sum_const_zero] using happly A hA
  · let q (e : Ω) := w e / f
    have hq (e : Ω) : 0 ≤ q e := div_nonneg (hw e) hf
    have hqsum : ∑ e, q e = 1 := by
      simp only [q, ← Finset.sum_div]
      exact div_self hf'
    refine ⟨f, pauliRecoveredEnsemble P Q horth k q hq hqsum, hf, hfEq, ?_⟩
    intro A hA
    rw [happly A hA, pauliRecoveredEnsemble_apply, Finset.smul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro e _
    rw [smul_smul, ← Complex.ofReal_mul, show f * q e = w e by simp [q, div_eq_mul_inv, ← mul_assoc, mul_comm f (w e), hf']]

def pauliRecoveredProcess [Nonempty I] (rate : Ω → (I × NonidentityPauli) → ℝ≥0)
    (Γ : ℝ≥0) (hΓ : 0 < Γ) (hRate : ∀ e j, rate e j ≤ Γ) (r : ℕ) (t : ℝ≥0) : QuantumChannel Reg Reg :=
  pauliRecoveredEnsemble P Q horth (r - 1)
    (pauliPositionProbability (I := I) SX SZ rate Γ hΓ hRate t)
    (pauliPositionProbability_nonneg (I := I) SX SZ rate Γ hΓ hRate t)
    (pauliPositionProbability_sum_one (I := I) SX SZ rate Γ hΓ hRate t)

/-- A single identity component and failure channel apply on the full
ground space and on all its finite reference extensions. -/
def recoveryFailureBound (F : QuantumChannel Reg Reg) (bound : ℝ) : Prop :=
    ∃ (failure : ℝ) (bad : QuantumChannel Reg Reg),
      0 ≤ failure ∧ failure ≤ bound ∧
      ∀ (m : ℕ) (A : OperatorMatrix m Reg), (∀ i j, (Ground).comp ((A i j).comp Ground) = A i j) →
        OperatorMatrix.map F.toLinearMap A =
          fun i j => ((1 - failure : ℝ) : ℂ) • A i j + (failure : ℂ) • bad (A i j)

theorem recoveryFailureBound_mono {F : QuantumChannel Reg Reg} {a b : ℝ} (hab : a ≤ b)
    (h : recoveryFailureBound P Q horth F a) : recoveryFailureBound P Q horth F b := by
  obtain ⟨f, bad, hf, hfa, happly⟩ := h
  exact ⟨f, bad, hf, hfa.trans hab, happly⟩

/-- The finite process has a logical-input-independent failure weight
bounded by the probability of exiting the ball. -/
theorem pauli_final_recovery {d r : ℕ} [Nonempty I]
    (hd : SemanticStabilizerDistance (binaryCSSSourceValidStabilizerOfParityChecks P Q horth) d)
    (hr : 2 * (r - 1) < d) (rate : Ω → (I × NonidentityPauli) → ℝ≥0)
    (Γ : ℝ≥0) (hΓ : 0 < Γ) (hRate : ∀ e j, rate e j ≤ Γ) (t : ℝ≥0) :
    recoveryFailureBound P Q horth (pauliRecoveredProcess P Q horth rate Γ hΓ hRate r t)
      (pauliFirstExitProbability (I := I) SX SZ rate Γ hΓ hRate r t) := by
  unfold recoveryFailureBound pauliRecoveredProcess
  obtain ⟨f, bad, hf, hfail, happly⟩ := pauliRecoveredEnsemble_failure_channel P Q horth hd hr
    (pauliPositionProbability (I := I) SX SZ rate Γ hΓ hRate t)
    (pauliPositionProbability_nonneg (I := I) SX SZ rate Γ hΓ hRate t)
    (pauliPositionProbability_sum_one (I := I) SX SZ rate Γ hΓ hRate t)
  refine ⟨f, bad, hf, ?_, fun m A hA => funext fun i => funext fun j => happly _ (hA i j)⟩
  have hstay := pauliPositionProbability_ball_ge (I := I) SX SZ rate Γ hΓ hRate r t
  linarith only [hfail, hstay]

end

end QLDPCEncoding
