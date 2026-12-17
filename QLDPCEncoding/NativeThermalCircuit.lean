import QLDPCEncoding.NativeCoherentGibbs
import QLDPCEncoding.NativeExtractionCircuit
import QLDPCEncoding.NativePauliWriteCircuit
import QLDPCEncoding.HadamardInitialization
import QLDPCEncoding.SystematicEncodingCircuit

/-!
# The scheduled native syndrome write and erase

The systematic encoder runs with the original syndrome flags retained.
The scheduled writer and extraction then leave the physical output in
the checked syndrome basis and return every other wire to zero.
-/

namespace QLDPCEncoding

open QEC.Coding QEC.Coding.PauliSymplectic QEC.Semantics
open scoped TensorProduct

noncomputable section

set_option synthInstance.maxSize 16384
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000

variable {A B C D E F G : Type} [Group G]
  [Fintype A] [Fintype B] [Fintype C] [Fintype D] [Fintype E] [Fintype F] [Fintype G]
  [DecidableEq A] [DecidableEq B] [DecidableEq C] [DecidableEq D] [DecidableEq E] [DecidableEq F]
  [DecidableEq G]
variable {L : PairedLabels A G} {R : PairedLabels B G} {H : Matrix C A Bit} {J : Matrix D B Bit}
variable (P : SystematicNativePivot L H) (Q : SystematicNativePivot R.reverseTranslations J)
variable (KA : Module.Basis E Bit (LinearMap.ker H.mulVecLin))
  (KB : Module.Basis F Bit (LinearMap.ker J.mulVecLin))

local instance nativeThermalCircuitFreeFintype : Fintype (SystematicFreeSites P Q) := Fintype.ofFinite _

local instance nativeThermalCircuitFreeDecidableEq : DecidableEq (SystematicFreeSites P Q) :=
  inferInstanceAs (DecidableEq {p : Face A B G // p ∉ systematicXSites P Q ∪ systematicZSites P Q})

local notation "Σs" => NativeSyndromeSites E D C F G
local notation "Λ" => SystematicFreeSites P Q
local notation "W" => NativePauliWriteWorkspace A B C D G
local notation "Flags" => AdditionWires Σs (Face A B G) W
local notation "Data" => Qubit.QubitRegister (Face A B G)
local notation "Hz" => nativeZChecks L R H J KA
local notation "Hx" => nativeXChecks L R H J KB
local notation "FlagsData" => Qubit.QubitRegister Flags ⊗[ℂ] Data

attribute [local instance] nativePauliWriteFlagsDecidableEq

include KA KB in
theorem nativeSyndromeInput_card : Fintype.card Σs + Fintype.card Λ = Fintype.card (Face A B G) := by
  have h := (nativeSyndromeUnitary P Q KA KB).toLinearEquiv.finrank_eq
  rw [Qubit.finrank_qubitRegister (Σs ⊕ Λ), Qubit.finrank_qubitRegister (Face A B G), Fintype.card_sum] at h
  exact Nat.pow_right_injective (by decide : (2 : ℕ) ≤ 2) h

include P Q KA KB in
theorem nativeScheduledCleanWires_le : Fintype.card Flags ≤ (10+2*Fintype.card A+2*Fintype.card B) * Fintype.card (Face A B G) := by
  have hg := nativePauliWrite_workspace_le P Q
  have hm := nativeSyndromeInput_card P Q KA KB
  change Fintype.card (Σs ⊕ (Face A B G ⊕ W)) ≤ _
  rw [@Fintype.card_sum Σs (Face A B G ⊕ W) _ _, @Fintype.card_sum (Face A B G) W _ _]
  simp only [add_mul] at hg ⊢
  omega

private def flagInputPlacement : Σs ↪ Flags := ⟨Sum.inl, Sum.inl_injective⟩

private def padSyndromeWork : Qubit.QubitRegister Σs →ₗ[ℂ] Qubit.QubitRegister Flags :=
  (EuclideanSpace.basisFun (Bits Σs) ℂ).toBasis.constr ℂ fun x => ket Flags (additionWord x 0 0)

private theorem padSyndromeWork_on_ket (s : Bits Σs) :
    (padSyndromeWork (A := A) (B := B)) (ket Σs s) = ket Flags (additionWord s 0 0) :=
  Module.Basis.constr_basis (EuclideanSpace.basisFun (Bits Σs) ℂ).toBasis ℂ _ s

private def nativeThermalEncodeInput : Qubit.QubitRegister (Σs ⊕ Λ) →ₗ[ℂ] FlagsData :=
  (TensorProduct.map padSyndromeWork (LinearMap.id : Module.End ℂ Data)).comp
    (nativeEncodeWithFlags (E := E) (F := F) P Q)

private theorem nativeThermalEncodeInput_on_ket (w : Bits (Σs ⊕ Λ)) :
    nativeThermalEncodeInput P Q (ket (Σs ⊕ Λ) w) =
      ket Flags (additionWord (w ∘ Sum.inl) 0 0) ⊗ₜ[ℂ] systematicEncode P Q (ket Λ (w ∘ Sum.inr)) := by
  change TensorProduct.map padSyndromeWork LinearMap.id
    (nativeEncodeWithFlags P Q (ket (Σs ⊕ Λ) w)) = _
  with_unfolding_all rw [nativeEncodeWithFlags_on_ket P Q w]
  rw [TensorProduct.map_tmul, padSyndromeWork_on_ket, LinearMap.id_apply]

/-- Place the input qubits on the flag and free sites with zeros elsewhere. -/
def nativeThermalInputPlacement : Qubit.QubitRegister (Σs ⊕ Λ) →ₗ[ℂ] FlagsData :=
  (EuclideanSpace.basisFun (Bits (Σs ⊕ Λ)) ℂ).toBasis.constr ℂ fun w =>
    ket Flags (additionWord (w ∘ Sum.inl) 0 0) ⊗ₜ[ℂ]
      zeroPadCoordinates (systematicXSites P Q) (systematicZSites P Q) (ket Λ (w ∘ Sum.inr))

/-- The initialization uses the single physical Hadamard layer and the
given physical CNOT schedule, in that order. -/
def nativeThermalInputCircuit (layers : List (List (CNOT (Face A B G)))) :
    Qubit.QubitRegister (Σs ⊕ Λ) →ₗ[ℂ] FlagsData :=
  let cnot := (coherent (CNOT.runPermutation layers.flatten)).toLinearEquiv.toLinearMap
  (TensorProduct.map LinearMap.id (cnot.comp (hadamardLayer (systematicXSites P Q)))).comp
    (nativeThermalInputPlacement P Q)

theorem nativeThermalInputCircuit_eq (layers : List (List (CNOT (Face A B G))))
    (h : CNOT.linearRun layers.flatten = (systematicNormalizer P Q).symm.toLinearMap) :
    nativeThermalInputCircuit (E := E) (F := F) P Q layers = nativeThermalEncodeInput P Q := by
  have hc := systematicEncode_eq_of_circuit P Q layers h
  apply (EuclideanSpace.basisFun (Qubit.Bitstring (Σs ⊕ Λ)) ℂ).toBasis.ext
  intro w
  change Bits (Σs ⊕ Λ) at w
  change nativeThermalInputCircuit P Q layers (ket (Σs ⊕ Λ) w) =
    nativeThermalEncodeInput P Q (ket (Σs ⊕ Λ) w)
  rw [nativeThermalEncodeInput_on_ket]
  have hp : nativeThermalInputPlacement P Q (ket (Σs ⊕ Λ) w) =
      ket Flags (additionWord (w ∘ Sum.inl) 0 0) ⊗ₜ[ℂ]
        zeroPadCoordinates (systematicXSites P Q) (systematicZSites P Q) (ket Λ (w ∘ Sum.inr)) :=
    Module.Basis.constr_basis (EuclideanSpace.basisFun (Bits (Σs ⊕ Λ)) ℂ).toBasis ℂ _ w
  have hinit : (coherent (CNOT.runPermutation layers.flatten)).toLinearEquiv.toLinearMap
      (hadamardLayer (systematicXSites P Q)
        (zeroPadCoordinates (systematicXSites P Q) (systematicZSites P Q) (ket Λ (w ∘ Sum.inr)))) =
      systematicEncode P Q (ket Λ (w ∘ Sum.inr)) := by
    rw [← LinearMap.comp_apply (hadamardLayer _) (zeroPadCoordinates _ _),
      ← prepareCoordinates_eq_hadamardLayer, ← hc] <;> rfl
  rw [nativeThermalInputCircuit, LinearMap.comp_apply, hp, TensorProduct.map_tmul, LinearMap.id_apply,
    LinearMap.comp_apply, hinit]

/-- Execute the syndrome circuit after the fixed encoder initialization. -/
def nativeScheduledWriteErase (c : NativePauliWriteCircuit P Q KA KB)
    (layers : List (List (CheckExtractionGate Flags (Face A B G)))) : Qubit.QubitRegister (Σs ⊕ Λ) →ₗ[ℂ] FlagsData :=
  ((layers.flatten.map CheckExtractionGate.operator).prod).comp (c.run.comp (nativeThermalEncodeInput P Q))

/-- The full gate schedule, including initialization of the code block. -/
def nativeScheduledThermalUnitary (init : List (List (CNOT (Face A B G))))
    (c : NativePauliWriteCircuit P Q KA KB) (layers : List (List (CheckExtractionGate Flags (Face A B G)))) :
    Qubit.QubitRegister (Σs ⊕ Λ) →ₗ[ℂ] FlagsData :=
  ((layers.flatten.map CheckExtractionGate.operator).prod).comp (c.run.comp (nativeThermalInputCircuit P Q init))

theorem nativeScheduledThermalUnitary_eq (init : List (List (CNOT (Face A B G))))
    (c : NativePauliWriteCircuit P Q KA KB) (layers : List (List (CheckExtractionGate Flags (Face A B G))))
    (h : CNOT.linearRun init.flatten = (systematicNormalizer P Q).symm.toLinearMap) :
    nativeScheduledThermalUnitary P Q KA KB init c layers = nativeScheduledWriteErase P Q KA KB c layers := by
  rw [nativeScheduledThermalUnitary, nativeScheduledWriteErase,
    nativeThermalInputCircuit_eq (E := E) (F := F) P Q init h]

private theorem nativeScheduledWriteErase_eq (c : NativePauliWriteCircuit P Q KA KB)
    (layers : List (List (CheckExtractionGate Flags (Face A B G)))) (order : List Σs)
    (hn : order.Nodup) (hall : ∀ a, a ∈ order)
    (hl : (layers.flatten.map CheckExtractionGate.operator).prod =
      (order.map fun a => extractNativeCheck (flagInputPlacement (A := A) (B := B) a)
        (toQubitOperator (binaryCSSParityCheckGenerators Hz Hx a))).prod) :
    nativeScheduledWriteErase P Q KA KB c layers =
      (TensorProduct.mk ℂ (Qubit.QubitRegister Flags) Data (ket Flags 0)).comp
        (nativeSyndromeUnitary P Q KA KB).toLinearEquiv.toLinearMap := by
  apply (EuclideanSpace.basisFun (Qubit.Bitstring (Σs ⊕ Λ)) ℂ).toBasis.ext
  intro w
  change Bits (Σs ⊕ Λ) at w
  change ((layers.flatten.map CheckExtractionGate.operator).prod)
        (c.run (nativeThermalEncodeInput P Q (ket (Σs ⊕ Λ) w))) =
      ket Flags 0 ⊗ₜ[ℂ] nativeSyndromeUnitary P Q KA KB (ket (Σs ⊕ Λ) w)
  with_unfolding_all rw [nativeThermalEncodeInput_on_ket P Q w, c.run_on_clean,
    nativeSyndromeUnitary_on_ket P Q KA KB w, hl]
  let s : Bits Σs := w ∘ Sum.inl
  let r : Bits Flags := additionWord s 0 0
  let v := toQubitOperator (nativeSyndromeWritePauli P Q KA KB s) (systematicEncode P Q (ket Λ (w ∘ Sum.inr)))
  let S := fun a => toQubitOperator (binaryCSSParityCheckGenerators Hz Hx a)
  have hr (a : Σs) : r (flagInputPlacement a) = s a := rfl
  have hzero (p : Flags) (hp : p ∉ Set.range (flagInputPlacement (A := A) (B := B))) : r p = 0 := by
    rcases p with a | f | z
    · exact (hp ⟨a, rfl⟩).elim
    · rfl
    · rfl
  exact extractionProduct_erase flagInputPlacement S order hn hall r s v hr hzero
    (nativeSyndromeWrite_on_check P Q KA KB s (ket Λ (w ∘ Sum.inr)))

/-- With the systematic encoder as initialization, the scheduled gates
give the diagonalizing unitary and reset the enlarged flag register. -/
theorem exists_nativeScheduledWriteErase (c : NativePauliWriteCircuit P Q KA KB) :
    let w := Fintype.card A * Fintype.card B
    let d := 2 * Fintype.card E * Fintype.card D + 2 * Fintype.card C * Fintype.card F
    ∃ layers : List (List (CheckExtractionGate Flags (Face A B G))),
      (∀ layer ∈ layers, layer.Pairwise (fun g h => Disjoint g.wires h.wires)) ∧
      nativeScheduledWriteErase P Q KA KB c layers =
        (TensorProduct.mk ℂ (Qubit.QubitRegister Flags) Data (ket Flags 0)).comp
          (nativeSyndromeUnitary P Q KA KB).toLinearEquiv.toLinearMap ∧
      layers.flatten.length ≤ (w + 2) * Fintype.card Σs ∧ layers.length ≤ (w + 2) * (w * d + 1) := by
  obtain ⟨layers, order, hv, hn, hall, hl, hg, hd⟩ :=
    exists_nativeExtractionLayers L R H J KA KB (flagInputPlacement (A := A) (B := B))
  exact ⟨layers, hv, nativeScheduledWriteErase_eq P Q KA KB c layers order hn hall hl, hg, hd⟩

end

end QLDPCEncoding
