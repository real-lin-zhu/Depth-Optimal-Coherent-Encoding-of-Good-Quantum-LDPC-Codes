import QLDPCEncoding.NativeRecoveryResources

/-!
# Recovery of a physical Pauli from its exact syndrome
-/

namespace QLDPCEncoding

open QEC.Coding QEC.Coding.LocallyMinimalDistance QEC.Coding.PauliSymplectic

noncomputable section

variable {I : Type} [Fintype I] [DecidableEq I]

theorem cssReducedWeight_le_physicalWeight (SX SZ : Submodule Bit (Bits I)) (e : Binary I) :
    cssReducedWeight SX SZ e ≤ weight e := by
  exact Nat.sInf_le ⟨(0, 0), ⟨SX.zero_mem, SZ.zero_mem⟩, by
    simp [pauliPairWeight, pauliOfComponents, weight, support, xSupport, zSupport]⟩

theorem cssReducedWeight_eq_zero_iff_generated {Z X : Type} [Fintype Z] [Fintype X]
    (P : Bits I →ₗ[Bit] Bits Z) (Q : Bits I →ₗ[Bit] Bits X)
    (horth : ∀ p q, wordPairing (parityCheckRow P p) (parityCheckRow Q q) = 0) (e : Binary I) :
    cssReducedWeight (parityCheckRowCode Q).carrier (parityCheckRowCode P).carrier e = 0 ↔
      (binaryCSSStabilizerCodeOfParityChecks P Q horth).InGeneratedGroupUpToSign e :=
  (cssReducedWeight_eq_zero_iff _ _ e).trans (inGeneratedGroupUpToSign_binaryCSSStabilizerCodeOfParityChecks_iff P Q horth e).symm

namespace Tanner

variable {A C D E F G : Type} [Group G] [Fintype G] [DecidableEq G] [Fintype A]
  [Fintype C] [Fintype D] [Fintype E] [Fintype F]
  [DecidableEq A] [DecidableEq C] [DecidableEq D] [DecidableEq E] [DecidableEq F]
  (L : PairedLabels A G) (H : Matrix C A Bit) (J : Matrix D A Bit)
  (KA : Module.Basis E Bit (LinearMap.ker H.mulVecLin)) (KB : Module.Basis F Bit (LinearMap.ker J.mulVecLin))

set_option maxHeartbeats 800000 in
/-- With an exact syndrome, both native implementations leave a
stabilizer up to sign whenever the physical Pauli weight is in range. -/
theorem HasNativeJointRecovery.corrects_exact {rho lam : ℝ} {seq size depth : ℕ}
    (h : HasNativeJointRecovery H J KA KB L rho lam seq size depth) :
    let P := nativeZChecks L L H J KA
    let Q := nativeXChecks L L H J KB
    let code := binaryCSSStabilizerCodeOfParityChecks P Q (nativeChecks_orthogonal L L H J KA KB)
    ∃ (worklist parallel : Bits ((Bool × Face E D G) ⊕ (Bool × Face C F G)) → Binary (Face A A G)),
      ∀ e : Binary (Face A A G),
        (weight e : ℝ) ≤ jointRecoveryRadius rho (Fintype.card A) lam * Fintype.card (Face A A G) →
        let reported := stabilizerSyndrome (binaryCSSParityCheckGenerators P Q) e
        code.InGeneratedGroupUpToSign (binaryMul e (worklist reported)) ∧
          code.InGeneratedGroupUpToSign (binaryMul e (parallel reported)) := by
  obtain ⟨xOrder, zOrder, xMoves, zMoves, _, _, hRecover⟩ := h
  let P := nativeZChecks L L H J KA
  let Q := nativeXChecks L L H J KB
  let SX := (parityCheckRowCode Q).carrier
  let SZ := (parityCheckRowCode P).carrier
  let worklist := nativeIndexedWorklistPauliCorrection L L H J KA KB xOrder zOrder
  let circuit := nativeJointParallelCircuit L L H J KA KB xMoves zMoves rho lam
  let parallel (reported : Bits ((Bool × Face E D G) ⊕ (Bool × Face C F G))) :=
    let output := circuit.eval (bitBoolEquiv ∘ reported)
    pauliOfComponents (fun p => bitBoolEquiv.symm (output (.inl p))) (fun p => bitBoolEquiv.symm (output (.inr p)))
  refine ⟨worklist, parallel, ?_⟩
  intro e he
  let reported := stabilizerSyndrome (binaryCSSParityCheckGenerators P Q) e
  obtain ⟨_, hRes⟩ := hRecover reported
  have hBudget : (cssReducedWeight SX SZ e : ℝ) ≤
      jointRecoveryRadius rho (Fintype.card A) lam * Fintype.card (Face A A G) :=
    (by exact_mod_cast cssReducedWeight_le_physicalWeight SX SZ e :
      (cssReducedWeight SX SZ e : ℝ) ≤ weight e).trans he
  have hZero : HammingWeight (reported + stabilizerSyndrome (binaryCSSParityCheckGenerators P Q) e) = 0 := by
    rw [show stabilizerSyndrome (binaryCSSParityCheckGenerators P Q) e = reported from rfl, binary_add_self, HammingWeight_zero]
  have hBoth := hRes e
  dsimp only at hBoth
  change (cssReducedWeight SX SZ e : ℝ) + (HammingWeight (reported + reported) : ℝ) ≤ _ →
    (cssReducedWeight SX SZ (binaryMul e (worklist reported)) : ℝ) ≤
      jointRecoveryCoefficient rho (Fintype.card A) lam * (HammingWeight (reported + reported) : ℝ) ∧
    (cssReducedWeight SX SZ (binaryMul e (parallel reported)) : ℝ) ≤
      jointRecoveryCoefficient rho (Fintype.card A) lam * (HammingWeight (reported + reported) : ℝ) at hBoth
  rw [show HammingWeight (reported + reported) = 0 from hZero, Nat.cast_zero, add_zero, mul_zero] at hBoth
  obtain ⟨hw, hp⟩ := hBoth hBudget
  have hStab := cssReducedWeight_eq_zero_iff_generated P Q (nativeChecks_orthogonal L L H J KA KB)
  exact ⟨(hStab _).mp (Nat.eq_zero_of_le_zero (by exact_mod_cast hw)),
    (hStab _).mp (Nat.eq_zero_of_le_zero (by exact_mod_cast hp))⟩

end Tanner

end

end QLDPCEncoding
