import QLDPCEncoding.CompleteTraceNorm
import QLDPCEncoding.PauliRecoveredEnsemble

/-!
# Diamond distance of the recovered channel on the code
-/

namespace QLDPCEncoding

open QEC.Semantics

noncomputable section

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteQuantumSystem H]

/-- Half the completely bounded trace norm of the difference, restricted
to inputs supported on the code and an arbitrary finite reference. -/
def halfDiamondDistanceOn (P : Operator H) (Φ Ψ : Operator H →ₗ[ℂ] Operator H) : ℝ :=
  sSup {r | ∃ (m : ℕ) (A : OperatorMatrix m H),
    (∀ i j, P.comp ((A i j).comp P) = A i j) ∧ traceNorm (operatorOfBlocks m A) ≤ 1 ∧
      r = traceNorm (operatorOfBlocks m (OperatorMatrix.map Φ A - OperatorMatrix.map Ψ A)) / 2}

private theorem supportedDiamond_values_nonempty (P : Operator H) (Φ Ψ : Operator H →ₗ[ℂ] Operator H) :
    {r | ∃ (m : ℕ) (A : OperatorMatrix m H),
      (∀ i j, P.comp ((A i j).comp P) = A i j) ∧ traceNorm (operatorOfBlocks m A) ≤ 1 ∧
        r = traceNorm (operatorOfBlocks m (OperatorMatrix.map Φ A - OperatorMatrix.map Ψ A)) / 2}.Nonempty := by
  have hz : traceNorm (0 : Operator (ReferenceRegister (Fin 1) H)) = 0 := (traceNorm_eq_zero_iff _).mpr rfl
  have hn (T : Operator H →ₗ[ℂ] Operator H) : OperatorMatrix.map T (0 : OperatorMatrix 1 H) = 0 := by
    apply Matrix.ext
    intro i j
    change T 0 = 0
    exact map_zero T
  refine ⟨0, 1, 0, ?_, ?_, ?_⟩
  · intro i j
    change P.comp ((0 : Operator H).comp P) = 0
    rw [LinearMap.zero_comp, LinearMap.comp_zero]
  · simp only [map_zero, hz, zero_le_one]
  · simp only [hn, sub_self, map_zero, hz, zero_div]

/-- A common failure component of weight `f` gives half diamond distance
at most `f`, even for non-Hermitian normalized input operators. -/
theorem halfDiamondDistanceOn_le_of_failure (P : Operator H) (F bad : QuantumChannel H H)
    {f : ℝ} (hf : 0 ≤ f)
    (h : ∀ (m : ℕ) (A : OperatorMatrix m H), (∀ i j, P.comp ((A i j).comp P) = A i j) →
      OperatorMatrix.map F.toLinearMap A =
        fun i j => ((1 - f : ℝ) : ℂ) • A i j + (f : ℂ) • bad (A i j)) :
    halfDiamondDistanceOn P F.toLinearMap LinearMap.id ≤ f := by
  unfold halfDiamondDistanceOn
  apply csSup_le (supportedDiamond_values_nonempty P _ _)
  rintro _ ⟨m, A, hA, hn, rfl⟩
  have hdiff : OperatorMatrix.map F.toLinearMap A - OperatorMatrix.map LinearMap.id A =
      (f : ℂ) • (OperatorMatrix.map bad.toLinearMap A - A) := by
    rw [h m A hA]
    apply Matrix.ext
    intro i j
    change ((1 - f : ℝ) : ℂ) • A i j + (f : ℂ) • bad (A i j) - A i j =
      (f : ℂ) • (bad (A i j) - A i j)
    simp only [Complex.ofReal_sub, Complex.ofReal_one, sub_smul, one_smul, smul_sub]
    abel
  rw [hdiff, map_smul, map_sub, traceNorm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hf]
  let U := operatorOfBlocks m (OperatorMatrix.map bad.toLinearMap A)
  let V := operatorOfBlocks m A
  have hUV : traceNorm (U - V) ≤ 2 := calc
    _ ≤ traceNorm U + traceNorm V := by
      simpa only [sub_eq_add_neg, traceNorm_neg] using traceNorm_add_le U (-V)
    _ ≤ 2 := by linarith only [traceNorm_channel_onReference_le bad m A, hn]
  exact (div_le_iff₀ (by norm_num)).mpr (mul_le_mul_of_nonneg_left hUV hf)

section CSS

open QEC.Coding QEC.Coding.CSSGibbs

variable {I κZ κX : Type} [Fintype I] [DecidableEq I]
  [Fintype κZ] [Fintype κX] [DecidableEq κZ] [DecidableEq κX]
  (P : Bits I →ₗ[Bit] Bits κZ) (Q : Bits I →ₗ[Bit] Bits κX)
  (horth : ∀ p q, wordPairing (parityCheckRow P p) (parityCheckRow Q q) = 0)

theorem recoveryFailureBound_halfDiamondDistance_le
    {Φ : QuantumChannel (Qubit.QubitRegister I) (Qubit.QubitRegister I)} {b : ℝ}
    (h : recoveryFailureBound P Q horth Φ b) :
    halfDiamondDistanceOn (projector P Q horth 0) Φ.toLinearMap LinearMap.id ≤ b := by
  obtain ⟨f, bad, hf, hb, hm⟩ := h
  exact (halfDiamondDistanceOn_le_of_failure (projector P Q horth 0) Φ bad hf hm).trans hb

end CSS

end

end QLDPCEncoding
