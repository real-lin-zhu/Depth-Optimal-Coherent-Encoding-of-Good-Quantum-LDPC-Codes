import QLDPCEncoding.LocalQubitOperators
import QLDPCEncoding.MeasuredLightCones

/-!
# Operator support under disjoint two-qubit layers

Every gate is a physical unitary supported on a pair or singleton in
its layer matching. The conjugated operator is supported on its
forward cone. Gates disjoint from the current cone commute with it.
-/

namespace QLDPCEncoding

open QEC.Semantics

noncomputable section

variable {I : Type} [Fintype I] [DecidableEq I]

local notation "Reg" => Qubit.QubitRegister I
local notation "Unitary" => Reg ≃ₗᵢ[ℂ] Reg

def matchedQubits (partner : Equiv.Perm I) (i : I) : Finset I := {i, partner i}

structure PairedQubitLayer (I : Type) [Fintype I] [DecidableEq I] where
  partner : Equiv.Perm I
  involutive : Function.Involutive partner
  gates : List (I × (Qubit.QubitRegister I ≃ₗᵢ[ℂ] Qubit.QubitRegister I))
  supported : ∀ g ∈ gates, (⟨matchedQubits partner g.1⟩ : FiniteSubsystem I).OperatorSupportedOnRegister g.2.toLinearMap
  disjoint : gates.Pairwise fun g h => Disjoint (matchedQubits partner g.1) (matchedQubits partner h.1)

def pairedGateProgram : List (I × Unitary) → Unitary
  | [] => LinearIsometryEquiv.refl ℂ Reg
  | g :: rest => g.2.trans (pairedGateProgram rest)

def pairedCircuitUnitary : List (PairedQubitLayer I) → Unitary
  | [] => LinearIsometryEquiv.refl ℂ Reg
  | layer :: rest => (pairedGateProgram layer.gates).trans (pairedCircuitUnitary rest)

def qubitUnitaryConjugate (U : Unitary) (A : Operator Reg) : Operator Reg :=
  U.toLinearMap.comp (A.comp U.symm.toLinearMap)

theorem qubitUnitaryConjugate_trans (U V : Unitary) (A : Operator Reg) :
    qubitUnitaryConjugate (U.trans V) A = qubitUnitaryConjugate V (qubitUnitaryConjugate U A) := by
  apply LinearMap.ext
  intro x
  rfl

theorem qubitUnitaryConjugate_refl (A : Operator Reg) :
    qubitUnitaryConjugate (LinearIsometryEquiv.refl ℂ Reg) A = A := by
  apply LinearMap.ext
  intro x
  rfl

private theorem growSupport_partner_closed (partner : Equiv.Perm I) (hinv : Function.Involutive partner)
    {s : Finset I} {i : I} (hi : i ∈ growSupport partner s) : partner i ∈ growSupport partner s := by
  rcases Finset.mem_union.mp hi with h | h
  · exact Finset.mem_union_right _ (Finset.mem_image_of_mem partner h)
  · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp h
    exact Finset.mem_union_left _ (by simpa only [hinv j] using hj)

theorem qubitUnitaryConjugate_eq_of_commute (U : Unitary) {A : Operator Reg}
    (h : Commute U.toLinearMap A) : qubitUnitaryConjugate U A = A := by
  apply LinearMap.ext
  intro x
  have h' := DFunLike.congr_fun h.eq (U.symm x)
  change U (A (U.symm x)) = A (U (U.symm x)) at h'
  rw [U.apply_symm_apply] at h'
  exact h'

private theorem gateProgram_support_on_closed (partner : Equiv.Perm I) (hinv : Function.Involutive partner)
    (s : Finset I) (gates : List (I × Unitary))
    (hG : ∀ g ∈ gates, (⟨matchedQubits partner g.1⟩ : FiniteSubsystem I).OperatorSupportedOnRegister g.2.toLinearMap)
    (A : Operator Reg) (hA : (⟨growSupport partner s⟩ : FiniteSubsystem I).OperatorSupportedOnRegister A) :
    (⟨growSupport partner s⟩ : FiniteSubsystem I).OperatorSupportedOnRegister (qubitUnitaryConjugate (pairedGateProgram gates) A) := by
  let T : FiniteSubsystem I := ⟨growSupport partner s⟩
  induction gates generalizing A with
  | nil =>
    simpa only [pairedGateProgram, qubitUnitaryConjugate_refl] using hA
  | cons g rest ih =>
    rw [pairedGateProgram, qubitUnitaryConjugate_trans]
    apply ih (fun k hk => hG k (List.mem_cons_of_mem g hk))
    let S : FiniteSubsystem I := ⟨matchedQubits partner g.1⟩
    have hg : S.OperatorSupportedOnRegister g.2.toLinearMap := hG g (List.mem_cons_self)
    by_cases hi : g.1 ∈ T.selected
    · have hsub : S.selected ⊆ T.selected := by
        intro q hq
        rcases (Finset.mem_insert.mp hq) with rfl | h
        · exact hi
        · have he := Finset.mem_singleton.mp h
          rw [he]
          exact growSupport_partner_closed partner hinv hi
      have hU := qubitSupported_mono S T hsub hg
      have hAdj := qubitSupported_adjoint T hU
      rw [LinearIsometryEquiv.adjoint_toLinearMap_eq_symm] at hAdj
      exact T.supported_mul hU (T.supported_mul hA hAdj)
    · have hdis : Disjoint S.selected T.selected := by
        apply Finset.disjoint_left.mpr
        intro q hq hq'
        rcases Finset.mem_insert.mp hq with rfl | h
        · exact hi hq'
        · rw [Finset.mem_singleton.mp h] at hq'
          have h' := growSupport_partner_closed partner hinv hq'
          exact hi (by simpa only [hinv g.1] using h')
      rw [qubitUnitaryConjugate_eq_of_commute g.2 (qubitSupported_commute_of_disjoint S T hdis hg hA)]
      exact hA

theorem qubitSupported_layer (layer : PairedQubitLayer I)
    (s : Finset I) (A : Operator Reg) (hA : (⟨s⟩ : FiniteSubsystem I).OperatorSupportedOnRegister A) :
    (⟨growSupport layer.partner s⟩ : FiniteSubsystem I).OperatorSupportedOnRegister
      (qubitUnitaryConjugate (pairedGateProgram layer.gates) A) :=
  gateProgram_support_on_closed layer.partner layer.involutive s layer.gates layer.supported A
    (qubitSupported_mono ⟨s⟩ ⟨growSupport layer.partner s⟩ Finset.subset_union_left hA)

/-- The Heisenberg support of an operator transported forward through
the circuit lies in the forward matching cone of its original support. -/
theorem qubitSupported_circuit (layers : List (PairedQubitLayer I))
    (s : Finset I) (A : Operator Reg) (hA : (⟨s⟩ : FiniteSubsystem I).OperatorSupportedOnRegister A) :
    (⟨lightCone (layers.map PairedQubitLayer.partner) s⟩ : FiniteSubsystem I).OperatorSupportedOnRegister
      (qubitUnitaryConjugate (pairedCircuitUnitary layers) A) := by
  induction layers generalizing s A with
  | nil =>
    simpa only [pairedCircuitUnitary, qubitUnitaryConjugate_refl, lightCone, List.map_nil, List.foldl_nil] using hA
  | cons layer rest ih =>
    rw [pairedCircuitUnitary, qubitUnitaryConjugate_trans]
    exact ih (growSupport layer.partner s) _ (qubitSupported_layer layer s A hA)

end

end QLDPCEncoding
