import QLDPCEncoding.BoundedArityQubitCircuit
import QLDPCEncoding.MeasurementConeVariance
import QLDPCEncoding.RetainedQubitMeasurement

/-!
# Measurement spread for bounded-arity circuits with discard
-/

namespace QLDPCEncoding

open QEC.Coding QEC.Semantics QEC.Semantics.DensityOperator

noncomputable section

variable {I : Type} [Fintype I] [DecidableEq I] {arity : ℕ}

local notation "Reg" => Qubit.QubitRegister I

section
local notation "b" => qubitComputationalBasis I

theorem inputDeparture_supported (q : I) :
    (⟨{q}⟩ : FiniteSubsystem I).OperatorSupportedOnRegister (inputDeparture b q) := by
  classical
  have hentry (x y : Qubit.Bitstring I) : qubitEntry (inputDeparture b q) x y =
      if x = y ∧ y q ≠ 0 then 1 else 0 := by
    let a : Bits I := x
    let c : Bits I := y
    change inner ℂ (b a) (inputDeparture b q (b c)) = if a = c ∧ c q ≠ 0 then 1 else 0
    rw [inputDeparture, diagonalObservable_on_basis, inner_smul_right, (b).inner_eq_ite]
    by_cases h : a = c <;> by_cases hy : c q = 0 <;> simp [h, hy]
  apply qubitSupported_of_entries
  · rintro x y ⟨i, _, hi⟩
    rw [hentry]
    simp [show x ≠ y from fun h => hi (congrFun h i)]
  · intro x y u v hxy huv hxu hyv
    have hx : x q = u q := hxu q (Finset.mem_singleton_self q)
    have hy : y q = v q := hyv q (Finset.mem_singleton_self q)
    have singleton_eq (a c : Qubit.Bitstring I) (h : ∀ i ∉ ({q} : Finset I), a i = c i) :
        a = c ↔ a q = c q := by
      refine ⟨fun hh => congrFun hh q, fun hq => funext fun i => ?_⟩
      by_cases hi : i = q
      · rwa [hi]
      · exact h i (by simpa only [Finset.mem_singleton] using hi)
    simp only [hentry, singleton_eq x y hxy, singleton_eq u v huv, hx, hy]

theorem retained_hammingWeight_eq (S : FiniteSubsystem I) (x y : Bits I) :
    HammingWeight ((S.splitBitstring x).1 + (S.splitBitstring y).1 : Bits S.SelectedCoordinates) =
      (S.selected.filter (fun i => x i ≠ y i)).card := by
  classical
  have hb : ∀ a c : Bit, a + c ≠ 0 ↔ a ≠ c := by decide
  unfold HammingWeight hammingSupport
  apply Finset.card_bij (fun i _ => i.val)
  · intro i hi
    apply Finset.mem_filter.mpr
    refine ⟨i.property, ?_⟩
    have h := (Finset.mem_filter.mp hi).2
    change x i + y i ≠ 0 at h
    exact (hb _ _).mp h
  · intro a _ c _ h
    exact Subtype.ext h
  · intro i hi
    obtain ⟨hs, hne⟩ := Finset.mem_filter.mp hi
    refine ⟨⟨i, hs⟩, ?_, rfl⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hb _ _).mpr hne⟩

end

def boundedArityCircuitPureState (input : OrthonormalBasis (Bits I) ℂ Reg)
    (layers : List (BoundedArityQubitLayer I arity)) : DensityOperator Reg :=
  pureDensity (boundedArityCircuitUnitary layers (input 0)) (by simp)

def boundedArityCircuitOutputState (input : OrthonormalBasis (Bits I) ℂ Reg)
    (layers : List (BoundedArityQubitLayer I arity)) (S : FiniteSubsystem I) : DensityOperator S.selectedSystem :=
  S.selectedPartialTraceFromRegister.mapDensity (boundedArityCircuitPureState input layers)

/-- Local single-site input probes suffice for the arity-dependent depth
bound, with arbitrary output discard. -/
theorem boundedArityCircuit_depth_bound_of_separated_readout
    (input : OrthonormalBasis (Bits I) ℂ Reg)
    (hInput : ∀ q : I, (⟨{q}⟩ : FiniteSubsystem I).OperatorSupportedOnRegister (inputDeparture input q))
    (layers : List (BoundedArityQubitLayer I arity)) (ha : 1 ≤ arity)
    (S : FiniteSubsystem I) (readout : QubitProductReadout) (radius : ℝ) (hr : 0 ≤ radius)
    (hspread : hasSeparatedBornEvents (basisBornProbability (readout.basis S.SelectedCoordinates)
      (boundedArityCircuitOutputState input layers S)) radius) :
    radius ^ 2 / 64 ≤ (arity ^ (3 * layers.length) * S.selected.card : ℕ) := by
  let U := boundedArityCircuitUnitary layers
  let ρ := boundedArityCircuitPureState input layers
  let p := basisBornProbability (readout.basis S.SelectedCoordinates) (boundedArityCircuitOutputState input layers S)
  let footprints := layers.map (fun layer => layer.footprint ha)
  let cones (q : I) := GateNeighborhood.cone footprints {q}
  obtain ⟨f, hf, hv⟩ := exists_lipschitz_variance_of_separated_measurement p
    (basisBornProbability_nonneg _ _) hr hspread
  let full (w : Bits I) := f (S.splitBitstring w).1
  have hcone (q : I) (x y : Bits I) (hne : ∃ i ∉ cones q, x i ≠ y i) :
      inner ℂ (readout.basis I x) (outputDeparture input U q (readout.basis I y)) = 0 := by
    let cone : FiniteSubsystem I := ⟨cones q⟩
    have hs := qubitSupported_boundedArityCircuit layers ha {q} (inputDeparture input q) (hInput q)
    exact qubitSupported_readout_entry_zero cone readout hs x y hne
  have hcut (x y : Bits I) : |full x - full y| ≤ (S.selected.filter (fun i => x i ≠ y i)).card := by
    have h := hf (S.splitBitstring x).1 (S.splitBitstring y).1
    have he := congrArg (fun k : ℕ => (k : ℝ)) (retained_hammingWeight_eq S x y)
    with_unfolding_all exact h.trans_eq he
  have hVar := measurementVariance_le_cones input (readout.basis I) U cones S.selected full hcut hcone
  have hbound : (∑ q : I, (((cones q ∩ S.selected).card : ℕ) : ℝ) ^ 2) ≤
      ((arity ^ (3 * layers.length) * S.selected.card : ℕ) : ℝ) := by
    have hn : (∑ q : I, (cones q ∩ S.selected).card ^ 2) ≤ arity ^ (3 * layers.length) * S.selected.card := by
      simpa only [cones, footprints, List.length_map] using GateNeighborhood.sum_measured_cones_sq_le footprints S.selected
    exact_mod_cast hn
  have hprob : vectorMeasurementProbability (readout.basis I) (U (input 0)) = basisBornProbability (readout.basis I) ρ :=
    vectorMeasurementProbability_eq_born_pure (readout.basis I) (U (input 0)) (by simp)
  rw [hprob] at hVar
  have hm : measurementVariance p f = measurementVariance (basisBornProbability (readout.basis I) ρ) full :=
    retainedQubitBorn_variance S readout ρ f
  exact hv.trans (hm.le.trans (hVar.trans hbound))

end

end QLDPCEncoding
