import QLDPCEncoding.GibbsInputPurification
import QLDPCEncoding.NativeThermalCircuit
import QEC.Semantics.ErrorCorrection.ReferenceDecoupling

/-!
# Exact Gibbs preparation with a scheduled circuit

The input rotations, copying layer and discarding are followed by the
native Clifford schedule. Tracing out the reset work wires leaves the
normalized exponential of the literal native Hamiltonian.
-/

namespace QLDPCEncoding

open QEC.Semantics QEC.Semantics.DensityOperator
open scoped TensorProduct

noncomputable section

set_option synthInstance.maxSize 16384
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1500000

private def operatorSandwich {H K : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteQuantumSystem H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [FiniteQuantumSystem K]
    (T : H →ₗ[ℂ] K) : Operator H →ₗ[ℂ] Operator K where
  toFun A := T.comp (A.comp (LinearMap.adjoint T))
  map_add' A B := by ext x; simp
  map_smul' c A := by ext x; simp

variable {A C E F G : Type} [Group G] [Nonempty A]
  [Fintype A] [Fintype C] [Fintype E] [Fintype F] [Fintype G]
  [DecidableEq A] [DecidableEq C] [DecidableEq E] [DecidableEq F] [DecidableEq G]
variable {L R : PairedLabels A G} {H J : Matrix C A Bit}
variable (P : SystematicNativePivot L H) (Q : SystematicNativePivot R.reverseTranslations J)
variable (KA : Module.Basis E Bit (LinearMap.ker H.mulVecLin))
  (KB : Module.Basis F Bit (LinearMap.ker J.mulVecLin))

local instance nativeThermalPreparationFreeFintype : Fintype (SystematicFreeSites P Q) := Fintype.ofFinite _

local notation "Σs" => NativeSyndromeSites E C C F G
local notation "Λ" => SystematicFreeSites P Q
local notation "Flags" => AdditionWires Σs (Face A A G) (NativePauliWriteWorkspace A A C C G)
local notation "Input" => Qubit.QubitRegister (Σs ⊕ Λ)
local notation "FlagRegister" => Qubit.QubitRegister Flags
local notation "Data" => Qubit.QubitRegister (Face A A G)
local notation "Hz" => nativeZChecks L R H J KA
local notation "Hx" => nativeXChecks L R H J KB

attribute [local instance] nativePauliWriteFlagsDecidableEq

private def eraseAuxiliaryOperator (T : Input →ₗ[ℂ] (FlagRegister ⊗[ℂ] Data)) : Operator Input →ₗ[ℂ] Operator Data :=
  (partialTraceRightRaw Data FlagRegister).comp
    ((tensorSwap FlagRegister Data).conjOperatorLinearMap.comp (operatorSandwich T))

private theorem eraseAuxiliaryOperator_eq (T : Input →ₗ[ℂ] (FlagRegister ⊗[ℂ] Data))
    (hT : T = (TensorProduct.mk ℂ FlagRegister Data (ket Flags 0)).comp
      (nativeSyndromeUnitary P Q KA KB).toLinearEquiv.toLinearMap) :
    eraseAuxiliaryOperator P Q T = (nativeCoherentTransport P Q KA KB).conjOperatorLinearMap := by
  let U := nativeCoherentTransport P Q KA KB
  let b := EuclideanSpace.basisFun (Qubit.Bitstring (Σs ⊕ Λ)) ℂ
  have he (x : Input) : T x = ket Flags 0 ⊗ₜ[ℂ] U x := by rw [hT]; rfl
  have hf : inner ℂ (ket Flags 0) (ket Flags 0) = 1 := by
    exact OrthonormalBasis.inner_eq_ite (EuclideanSpace.basisFun (Bits Flags) ℂ) 0 0 |>.trans (if_pos rfl)
  apply QuditSubsystem.linearMap_ext_of_rankOne_basis b
  intro i j
  let M := (InnerProductSpace.rankOne ℂ (b i) (b j)).toLinearMap
  change partialTraceRightRaw Data FlagRegister ((tensorSwap FlagRegister Data).conjOperator
    (T.comp (M.comp (LinearMap.adjoint T)))) = U.conjOperator M
  dsimp only [M]
  rw [QuditSubsystem.comp_rankOne_comp_adjoint_reference, he, he]
  simp only [QuditSubsystem.conjOperator_rankOne, tensorSwap_apply_tmul, QuditSubsystem.partialTraceRightRaw_rankOne_tmul,
    hf, one_smul]

/-- The physical density operator after rotating and copying the input
qubits, discarding their copies, executing the Clifford schedule, and
discarding the reset work wires. -/
def nativeScheduledGibbsOutput (gap : Σs → ℝ) (β : ℝ) (init : List (List (CNOT (Face A A G))))
    (writer : NativePauliWriteCircuit P Q KA KB) (erase : List (List (CheckExtractionGate Flags (Face A A G)))) : Operator Data :=
  let v := gibbsInputPurification (thermalInputGaps P Q gap) β
  eraseAuxiliaryOperator P Q (nativeScheduledThermalUnitary P Q KA KB init writer erase)
    (partialTraceRightRaw Input Input ((InnerProductSpace.rankOne ℂ v v).toLinearMap))

/-- Lemma 11 and Theorem 5, keeping the costs of the two variable circuits
explicit. The erasure schedule is independent of the temperature. -/
theorem scheduledGibbsFromWriter (init : List (List (CNOT (Face A A G))))
    (writer : NativePauliWriteCircuit P Q KA KB)
    (hi : CNOT.linearRun init.flatten = (systematicNormalizer P Q).symm.toLinearMap) :
    let n := Fintype.card (Face A A G)
    let w := Fintype.card A * Fintype.card A
    let d := 2 * Fintype.card E * Fintype.card C + 2 * Fintype.card C * Fintype.card F
    ∃ erase : List (List (CheckExtractionGate Flags (Face A A G))),
      (∀ layer ∈ erase, layer.Pairwise (fun g h => Disjoint g.wires h.wires)) ∧
      nativeScheduledThermalUnitary P Q KA KB init writer erase =
        (TensorProduct.mk ℂ FlagRegister Data (ket Flags 0)).comp
          (nativeSyndromeUnitary P Q KA KB).toLinearEquiv.toLinearMap ∧
      CNOT.ValidLayers [gibbsCopyLayer (ι := Σs ⊕ Λ)] ∧
      Fintype.card (Σs ⊕ Λ) + (gibbsCopyLayer (ι := Σs ⊕ Λ)).length +
        Nat.card (systematicXSites P Q) + erase.flatten.length ≤ (w + 5) * n ∧
      3 + erase.length ≤ 3 + (w + 2) * (w * d + 1) ∧
      Fintype.card Flags + Fintype.card (Σs ⊕ Λ) ≤ (11+4*Fintype.card A) * n ∧
      ∀ (gap : Σs → ℝ) (β : ℝ),
        let X := (NormedSpace.exp ((-β : ℂ) • LinearMap.toContinuousLinearMap
          (nativeHamiltonian Hz Hx gap))).toLinearMap
        nativeScheduledGibbsOutput P Q KA KB gap β init writer erase =
          ((LinearMap.trace ℂ Data X).re : ℂ)⁻¹ • X := by
  intro n w d
  obtain ⟨erase, hv, hs, hg, hd⟩ := exists_nativeScheduledWriteErase P Q KA KB writer
  rw [← nativeScheduledThermalUnitary_eq P Q KA KB init writer erase hi] at hs
  have hc := gibbsCopyLayer_resources (ι := Σs ⊕ Λ)
  have hn := nativeSyndromeInput_card P Q KA KB
  have hn' : Fintype.card (Σs ⊕ Λ) = n := by rw [Fintype.card_sum]; exact hn
  refine ⟨erase, hv, hs, hc.1, ?_, Nat.add_le_add_left hd _, ?_, ?_⟩
  · have hx : Nat.card (systematicXSites P Q) ≤ n := by
      unfold n
      rw [← Nat.card_eq_fintype_card]
      exact Nat.card_le_card_of_injective _ Subtype.val_injective
    have he := hg.trans (Nat.mul_le_mul_left (w + 2)
      (show Fintype.card Σs ≤ n from (Nat.le_add_right _ _).trans_eq hn))
    rw [hc.2, hn', show (w+5)*n = (w+2)*n + 3*n by ring]
    omega
  · have hw : Fintype.card Flags ≤ (10+2*Fintype.card A+2*Fintype.card A) * n := nativeScheduledCleanWires_le P Q KA KB
    simp only [add_mul,mul_assoc] at hw ⊢
    omega
  · intro gap β
    dsimp only [nativeScheduledGibbsOutput]
    rw [gibbsInputPurification_discard (thermalInputGaps P Q gap) β,
      eraseAuxiliaryOperator_eq P Q KA KB _ hs]
    exact coherentThermalOutput_normalized_exp P Q KA KB gap β

end

end QLDPCEncoding
