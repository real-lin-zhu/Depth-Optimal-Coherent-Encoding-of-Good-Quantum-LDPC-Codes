import QLDPCEncoding.BoundedArityCircuitMeasurement
import QLDPCEncoding.BinaryFourierFactorization
import QLDPCEncoding.CSSLogicalPair
import QLDPCEncoding.CSSLowEnergySpread

/-!
# Low-energy and thermal preparation at bounded gate arity
-/

namespace QLDPCEncoding

open QEC.Coding QEC.Coding.CSSGibbs QEC.Coding.PauliSymplectic QEC.Coding.StabilizerCode QEC.Semantics

noncomputable section

def binaryFourierReadout : QubitProductReadout where
  basis _ := binaryFourierBasis
  factorizes := binaryFourierBasis_factorizes

/-- The variance estimate with any arity bound gives an explicit
logarithmic depth lower bound at a linear soundness radius. -/
theorem log_depth_of_linear_radius_arity (n depth arity : ℕ) (a radius : ℝ)
    (hn : 0 < n) (ha : 0 < a) (hr : a * n ≤ radius)
    (hvar : radius ^ 2 / 64 ≤ (arity ^ (3 * depth) * n : ℕ)) :
    Real.log (a ^ 2 * (n : ℝ) / 64) ≤ 3 * (depth : ℝ) * Real.log arity := by
  have hnr : 0 < (n : ℝ) := by exact_mod_cast hn
  have hvar' : radius ^ 2 / 64 ≤ (arity : ℝ) ^ (3 * depth) * (n : ℝ) := by exact_mod_cast hvar
  have hsq : (a * n) ^ 2 ≤ radius ^ 2 := (sq_le_sq₀ (by positivity) ((by positivity : 0 ≤ a * (n : ℝ)).trans hr)).mpr hr
  have hmul : (a ^ 2 * (n : ℝ) / 64) * (n : ℝ) ≤ (arity : ℝ) ^ (3 * depth) * (n : ℝ) := by
    calc
      _ = (a * (n : ℝ)) ^ 2 / 64 := by ring
      _ ≤ radius ^ 2 / 64 := div_le_div_of_nonneg_right hsq (by norm_num)
      _ ≤ _ := hvar'
  have hlog := Real.log_le_log (by positivity : 0 < a ^ 2 * (n : ℝ) / 64)
    (le_of_mul_le_mul_right hmul hnr)
  simpa only [Real.log_pow, Nat.cast_mul, Nat.cast_ofNat] using hlog

variable {I κZ κX : Type} [Fintype I] [DecidableEq I]
  [Fintype κZ] [DecidableEq κZ] [Nonempty κZ] [Fintype κX] [DecidableEq κX] [Nonempty κX]
variable (S : FiniteSubsystem I)
variable (P : Bits S.SelectedCoordinates →ₗ[Bit] Bits κZ) (Q : Bits S.SelectedCoordinates →ₗ[Bit] Bits κX)
variable (horth : ∀ p q, wordPairing (parityCheckRow P p) (parityCheckRow Q q) = 0)

local notation "SX" => LinearCode.carrier (parityCheckRowCode Q)
local notation "SZ" => LinearCode.carrier (parityCheckRowCode P)

variable (input : OrthonormalBasis (Bits I) ℂ (Qubit.QubitRegister I))
  (hInput : ∀ q : I, (⟨{q}⟩ : FiniteSubsystem I).OperatorSupportedOnRegister (inputDeparture input q))

include hInput

include horth in
/-- The low-energy bound uses the actual gate supports and only the
number of retained qubits. -/
theorem css_boundedArityCircuit_lowEnergy_depth_bound_of_pair {arity : ℕ} (ha : 1 ≤ arity)
    (x z : Bits S.SelectedCoordinates) (hx : P x = 0) (hz : Q z = 0) (hp : wordPairing x z = 1)
    {radius C ε n : ℝ} (hP : SmallWeightSoundness P SX radius C) (hQ : SmallWeightSoundness Q SZ radius C)
    (hC : 0 ≤ C) (hε : 0 < ε) (hr : 4 * C * ε ≤ radius)
    (hnZ : (Fintype.card κZ : ℝ) ≤ n) (hnX : (Fintype.card κX : ℝ) ≤ n)
    (layers : List (BoundedArityQubitLayer I arity))
    (henergy : realExpectation (boundedArityCircuitOutputState input layers S) (nativeHamiltonian P Q (checkSectorGap 1)) ≤
      ε / (32 * n)) : radius ^ 2 / 64 ≤ (arity ^ (3 * layers.length) * S.selected.card : ℕ) := by
  have hr' : 0 ≤ radius := (by positivity : 0 ≤ 4 * C * ε).trans hr
  rcases css_lowEnergy_measurement_spread P Q horth x z hx hz hp hP hQ hC hε hr hnZ hnX
      (boundedArityCircuitOutputState input layers S) henergy with hs | hs
  · apply boundedArityCircuit_depth_bound_of_separated_readout input hInput layers ha S computationalQubitReadout radius hr'
    with_unfolding_all exact hs
  · exact boundedArityCircuit_depth_bound_of_separated_readout input hInput layers ha S binaryFourierReadout radius hr' hs

theorem css_boundedArityCircuit_lowEnergy_depth_bound {d arity : ℕ} (ha : 1 ≤ arity)
    (hd : SemanticStabilizerDistance (binaryCSSSourceValidStabilizerOfParityChecks P Q horth) d)
    {radius C ε n : ℝ} (hP : SmallWeightSoundness P SX radius C) (hQ : SmallWeightSoundness Q SZ radius C)
    (hC : 0 ≤ C) (hε : 0 < ε) (hr : 4 * C * ε ≤ radius)
    (hnZ : (Fintype.card κZ : ℝ) ≤ n) (hnX : (Fintype.card κX : ℝ) ≤ n)
    (layers : List (BoundedArityQubitLayer I arity))
    (henergy : realExpectation (boundedArityCircuitOutputState input layers S) (nativeHamiltonian P Q (checkSectorGap 1)) ≤
      ε / (32 * n)) : radius ^ 2 / 64 ≤ (arity ^ (3 * layers.length) * S.selected.card : ℕ) := by
  obtain ⟨x, z, hx, hz, hp⟩ := exists_css_logical_pair_of_semanticDistance P Q horth hd
  exact css_boundedArityCircuit_lowEnergy_depth_bound_of_pair S P Q horth input hInput ha x z hx hz hp
    hP hQ hC hε hr hnZ hnX layers henergy

/-- At sufficiently low fixed temperature the same bound applies to
bounded-arity preparations within the thermal trace-distance threshold. -/
theorem exists_css_boundedArityCircuit_thermal_depth_bound {d arity : ℕ} (ha : 1 ≤ arity)
    (hd : SemanticStabilizerDistance (binaryCSSSourceValidStabilizerOfParityChecks P Q horth) d)
    (hSurjP : Function.Surjective P) (hSurjQ : Function.Surjective Q)
    {radius C ε n η : ℝ} (hP : SmallWeightSoundness P SX radius C) (hQ : SmallWeightSoundness Q SZ radius C)
    (hC : 0 ≤ C) (hε : 0 < ε) (hr : 4 * C * ε ≤ radius)
    (hnZ : (Fintype.card κZ : ℝ) ≤ n) (hnX : (Fintype.card κX : ℝ) ≤ n)
    (hη : η < ε / (32 * n)) :
    ∃ β₀ : ℝ, 0 ≤ β₀ ∧ ∀ β ≥ β₀, ∀ layers : List (BoundedArityQubitLayer I arity),
      physicalTraceDistance (boundedArityCircuitOutputState input layers S)
        (nativeGibbs P Q horth hSurjP hSurjQ (checkSectorGap n) β) ≤ η →
      radius ^ 2 / 64 ≤ (arity ^ (3 * layers.length) * S.selected.card : ℕ) := by
  obtain ⟨β₀, hb, hE⟩ := exists_nativeGibbs_lowEnergy_neighborhood P Q horth hSurjP hSurjQ _ η hη
  refine ⟨β₀, hb, fun β hβ layers hnear => ?_⟩
  exact css_boundedArityCircuit_lowEnergy_depth_bound S P Q horth input hInput ha hd hP hQ hC hε hr hnZ hnX layers
    (hE β hβ n hnZ hnX _ hnear).le

end

end QLDPCEncoding
