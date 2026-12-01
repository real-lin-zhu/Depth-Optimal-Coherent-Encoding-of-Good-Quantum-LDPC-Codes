import QLDPCEncoding.GibbsInputPurification
import QLDPCEncoding.NativeThermalResources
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

/-- Exact scheduled preparation including the rotations, copy layer,
and all discarded wires. -/
def HasNativeScheduledGibbsPreparation (gap : Σs → ℝ) (β : ℝ) : Prop :=
    let n := Fintype.card (Face A A G)
    let Δ := Fintype.card A
    let r := Fintype.card C
    let kA := Fintype.card E
    let kB := Fintype.card F
    let scale := (3 + 4 * r) * (Nat.log 2 n + 1)
    let X := (NormedSpace.exp ((-β : ℂ) • LinearMap.toContinuousLinearMap (nativeHamiltonian Hz Hx gap))).toLinearMap
    ∃ (init : List (List (CNOT (Face A A G)))) (writer : NativePauliWriteCircuit P Q KA KB)
      (erase : List (List (CheckExtractionGate Flags (Face A A G)))),
      CNOT.ValidLayers init ∧ CNOT.ValidLayers [gibbsCopyLayer (ι := Σs ⊕ Λ)] ∧
      (∀ layer ∈ erase, layer.Pairwise (fun g h => Disjoint g.wires h.wires)) ∧
      nativeScheduledGibbsOutput P Q KA KB gap β init writer erase = ((LinearMap.trace ℂ Data X).re : ℂ)⁻¹ • X ∧
      Fintype.card (Σs ⊕ Λ) + (gibbsCopyLayer (ι := Σs ⊕ Λ)).length +
        (Nat.card (systematicXSites P Q) + init.flatten.length + writer.gateCount + erase.flatten.length) ≤
          thermalGateConstant Δ r kA kB * scale * n + 2 * n ∧
      (1 + init.length + writer.depth + erase.length) + 2 ≤ thermalDepthConstant Δ r kA kB * scale + 2 ∧
      Fintype.card Flags + Fintype.card (Σs ⊕ Λ) ≤ 11 * n

/-- At fixed local degree the preparation uses the checked Clifford
schedule plus one rotation and one copy gate per input site. -/
theorem exists_nativeScheduledGibbsPreparation (hG : IsPGroup 2 G) (V : Subgroup G)
    (hV : ∀ e : V, e ^ 2 = 1) (hIndex : Nat.card (G ⧸ V) ≤ Nat.log 2 (Nat.card G)) (gap : Σs → ℝ) (β : ℝ) :
    HasNativeScheduledGibbsPreparation P Q KA KB gap β := by
  unfold HasNativeScheduledGibbsPreparation
  obtain ⟨init, writer, erase, hv, he, hsem, hg, hd, hw⟩ := exists_nativeLogarithmicThermalCircuit P Q KA KB hG V hV hIndex
  have hc := gibbsCopyLayer_resources (ι := Σs ⊕ Λ)
  have hn : Fintype.card (Σs ⊕ Λ) = Fintype.card (Face A A G) := by
    rw [Fintype.card_sum]
    exact nativeSyndromeInput_card P Q KA KB
  refine ⟨init, writer, erase, hv, hc.1, he, ?_, ?_, Nat.add_le_add_right hd _, ?_⟩
  · dsimp only [nativeScheduledGibbsOutput]
    rw [gibbsInputPurification_discard (thermalInputGaps P Q gap) β, eraseAuxiliaryOperator_eq P Q KA KB _ hsem]
    exact coherentThermalOutput_normalized_exp P Q KA KB gap β
  · rw [hc.2, hn]
    omega
  · rw [hn]
    omega

end

end QLDPCEncoding
