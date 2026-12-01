import QLDPCEncoding.BoundedArityCircuitMeasurement

/-!
# Pure product inputs prepared by one-qubit unitaries
-/

namespace QLDPCEncoding

open QEC.Semantics

noncomputable section

variable {I : Type} [Fintype I] [DecidableEq I]

local notation "Reg" => Qubit.QubitRegister I

/-- The product basis obtained by independently rotating each wire. -/
def oneQubitProductBasis (prep : BoundedArityQubitLayer I 1) : OrthonormalBasis (Bits I) ℂ Reg :=
  (qubitComputationalBasis I).map (localQubitGateProgram prep.gates)

private theorem inputDeparture_map (b : OrthonormalBasis (Bits I) ℂ Reg) (U : Reg ≃ₗᵢ[ℂ] Reg) (q : I) :
    inputDeparture (b.map U) q = qubitUnitaryConjugate U (inputDeparture b q) := by
  apply (b.map U).toBasis.ext
  intro x
  change inputDeparture (b.map U) q ((b.map U) x) = _
  rw [inputDeparture, diagonalObservable_on_basis]
  change (((if x q = 0 then (0 : ℝ) else 1) : ℝ) : ℂ) • U (b x) = U (inputDeparture b q (U.symm (U (b x))))
  rw [U.symm_apply_apply, inputDeparture, diagonalObservable_on_basis, map_smul]

omit [Fintype I] in
private theorem neighborhood_of_arity_one (p : GateNeighborhood I 1) (q : I) : p.neighbors q = {q} := by
  apply Finset.Subset.antisymm
  · intro i hi
    exact Finset.mem_singleton.mpr (Finset.card_le_one.mp (p.card_le q) i hi q (p.self_mem q))
  · intro i hi
    rw [Finset.mem_singleton.mp hi]
    exact p.self_mem q

/-- The rotated input probes are still supported on their individual
wires, so the variance bound counts only the subsequent circuit depth. -/
theorem oneQubitProductBasis_departure_supported (prep : BoundedArityQubitLayer I 1) (q : I) :
    (⟨{q}⟩ : FiniteSubsystem I).OperatorSupportedOnRegister (inputDeparture (oneQubitProductBasis prep) q) := by
  have hcone : (prep.footprint le_rfl).grow {q} = {q} := by
    ext i
    simp only [GateNeighborhood.grow, Finset.mem_biUnion, Finset.mem_singleton]
    constructor
    · rintro ⟨j, rfl, hj⟩
      simpa only [neighborhood_of_arity_one, Finset.mem_singleton] using hj
    · intro he
      refine ⟨q, rfl, ?_⟩
      rw [he]
      exact (prep.footprint le_rfl).self_mem q
  have h := qubitSupported_boundedArityLayer prep le_rfl {q} _ (inputDeparture_supported q)
  rw [hcone] at h
  simpa only [oneQubitProductBasis, inputDeparture_map] using h

/-- Use any chosen basis word as the circuit's initial state. -/
def recenteredInputBasis (input : OrthonormalBasis (Bits I) ℂ Reg) (w : Bits I) :
    OrthonormalBasis (Bits I) ℂ Reg :=
  input.reindex (Equiv.addLeft w).symm

@[simp]
theorem recenteredInputBasis_apply (input : OrthonormalBasis (Bits I) ℂ Reg) (w x : Bits I) :
    recenteredInputBasis input w x = input (w + x) := by
  simp [recenteredInputBasis]

/-- Translating the word labels only swaps the two local outcomes. -/
theorem recenteredInputBasis_departure_supported (input : OrthonormalBasis (Bits I) ℂ Reg) (w : Bits I) (q : I)
    (h : (⟨{q}⟩ : FiniteSubsystem I).OperatorSupportedOnRegister (inputDeparture input q)) :
    (⟨{q}⟩ : FiniteSubsystem I).OperatorSupportedOnRegister (inputDeparture (recenteredInputBasis input w) q) := by
  let S : FiniteSubsystem I := ⟨{q}⟩
  have hEq : inputDeparture (recenteredInputBasis input w) q =
      if w q = 0 then inputDeparture input q else 1 - inputDeparture input q := by
    apply (recenteredInputBasis input w).toBasis.ext
    intro x
    change inputDeparture (recenteredInputBasis input w) q (recenteredInputBasis input w x) = _
    rw [inputDeparture, diagonalObservable_on_basis, recenteredInputBasis_apply]
    by_cases hw : w q = 0
    · simp [hw, inputDeparture, diagonalObservable_on_basis]
    · have hBit : ∀ b : Bit, b ≠ 0 → b = 1 := by decide
      have hw' : w q = 1 := hBit _ hw
      by_cases hx : x q = 0
      · simp [hw', hx, inputDeparture, diagonalObservable_on_basis]
      · have hx' : x q = 1 := hBit _ hx
        have hTwo : (1 + 1 : Bit) = 0 := by decide
        simp [hw', hx', hTwo, inputDeparture, diagonalObservable_on_basis]
  rw [hEq]
  split_ifs
  · exact h
  · exact S.supported_sub S.supported_one h

end

end QLDPCEncoding
