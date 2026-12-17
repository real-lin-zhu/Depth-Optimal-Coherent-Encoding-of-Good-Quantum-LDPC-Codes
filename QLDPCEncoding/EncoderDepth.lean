import QLDPCEncoding.BoundedArityQubitCircuit
import QEC.Coding.QuantumTanner.Goodness

namespace QLDPCEncoding

open QEC.Semantics QEC.Coding.StabilizerCode

noncomputable section

variable {I : Type} [Fintype I] [DecidableEq I]

/-- The depth lower bound used in Theorem 4.1. A one-qubit input flip
interchanges orthogonal inputs in the logical subspace. The output code
contains both encoded inputs. The argument permits non-Clifford gates. -/
theorem encoder_distance_le_arity_pow_depth
    (code : SourceValidBinary I) {d arity : ℕ} (hd : SemanticStabilizerDistance code d)
    (ha : 1 ≤ arity) (layers : List (BoundedArityQubitLayer I arity))
    (q : I) (A : Operator (Qubit.QubitRegister I))
    (hA : (⟨{q}⟩ : FiniteSubsystem I).OperatorSupportedOnRegister A)
    (x y : Qubit.QubitRegister I) (hxy : inner ℂ y x = 0) (hy : y ≠ 0) (hflip : A x = y)
    (hxCode : boundedArityCircuitUnitary layers x ∈ code.1.code.carrier)
    (hyCode : boundedArityCircuitUnitary layers y ∈ code.1.code.carrier) :
    d ≤ arity ^ layers.length := by
  let C := GateNeighborhood.cone (layers.map (fun layer => layer.footprint ha)) {q}
  let S : FiniteSubsystem I := ⟨C⟩
  let U := boundedArityCircuitUnitary layers
  have hS : S.OperatorSupportedOnRegister (qubitUnitaryConjugate U A) :=
    qubitSupported_boundedArityCircuit layers ha {q} A hA
  have hLogical : ¬ DetectableOn code.1.code (qubitUnitaryConjugate U A) := by
    rintro ⟨c, hc⟩
    have h := hc (U y) hyCode (U x) hxCode
    have hf : qubitUnitaryConjugate U A (U x) = U y := by
      change U (A (U.symm (U x))) = U y
      rw [U.symm_apply_apply, hflip]
    rw [hf, U.inner_map_map, U.inner_map_map, hxy, mul_zero] at h
    exact hy (inner_self_eq_zero.mp h)
  have hcard : C.card ≤ arity ^ layers.length := by
    simpa [C] using GateNeighborhood.card_cone_le (layers.map (fun layer => layer.footprint ha)) {q}
  apply le_trans _ hcard
  by_contra! h
  obtain ⟨B, hB⟩ := hS
  apply hLogical
  rw [← hB]
  exact QEC.Coding.QuantumTanner.semanticStabilizerDistance_detectable_of_card_lt
    code hd (QEC.Locality.quditSubsystemOfFinite S)
      (by
        change Fintype.card S.SelectedCoordinates < d
        rw [S.card_selectedCoordinates]
        exact h) B

end
end QLDPCEncoding
