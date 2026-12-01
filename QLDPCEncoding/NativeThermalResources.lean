import QLDPCEncoding.LogarithmicPeriod
import QLDPCEncoding.NativeThermalCircuit
import QLDPCEncoding.SyndromeResourceScaling

/-!
# Logarithmic depth for the scheduled thermal unitary

The resource constants depend on the local label and basis counts. A
common dyadic period bounds all endpoint solves and both encoding shears.
-/

namespace QLDPCEncoding

open QEC.Semantics
open scoped TensorProduct

noncomputable section

set_option synthInstance.maxSize 16384
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1500000

def thermalGateConstant (Δ r kA kB : ℕ) : ℕ :=
  Δ ^ 2 + 2 * Δ * (Δ ^ 2 + 4 * (r * r * Δ) + 2 * (r * (Δ - r) * Δ) + 2 * r) +
    (8 * r * Δ * (kA + kB) + 16 * Δ * endpointGateConstant Δ r + 2 * Δ ^ 2) + (Δ ^ 2 + 2) * Δ ^ 2

def thermalDepthConstant (Δ r kA kB : ℕ) : ℕ :=
  1 + 2 * Δ ^ 2 + 16 * (r * r * Δ) + 8 * (r * (Δ - r) * Δ + 1) +
    (8 * Δ * (kA + kB) + 16 * endpointDepthConstant Δ r + 2) +
    (Δ ^ 2 + 2) * (Δ ^ 2 * (2 * kA * r + 2 * r * kB) + 1)

private theorem linearPeriod_le (a b t : ℕ) : a * t + b ≤ (a + b) * (t + 1) := by
  calc
    _ ≤ (a * t + b * t) + (a + b) := Nat.add_le_add (Nat.le_add_right _ _) (Nat.le_add_left _ _)
    _ = _ := by ring

variable {A C E F G : Type} [Group G] [Nonempty A]
  [Fintype A] [Fintype C] [Fintype E] [Fintype F] [Fintype G]
  [DecidableEq A] [DecidableEq C] [DecidableEq E] [DecidableEq F] [DecidableEq G]
variable {L R : PairedLabels A G} {H J : Matrix C A Bit}
variable (P : SystematicNativePivot L H) (Q : SystematicNativePivot R.reverseTranslations J)
variable (KA : Module.Basis E Bit (LinearMap.ker H.mulVecLin))
  (KB : Module.Basis F Bit (LinearMap.ker J.mulVecLin))

local instance nativeThermalResourcesFreeFintype : Fintype (SystematicFreeSites P Q) := Fintype.ofFinite _

local notation "Σs" => NativeSyndromeSites E C C F G
local notation "Λ" => SystematicFreeSites P Q
local notation "Flags" => AdditionWires Σs (Face A A G) (NativePauliWriteWorkspace A A C C G)
local notation "Data" => Qubit.QubitRegister (Face A A G)

attribute [local instance] nativePauliWriteFlagsDecidableEq

/-- The resource bounds and clean-output semantics of the native
syndrome circuit. -/
def HasNativeLogarithmicThermalCircuit : Prop :=
    let n := Fintype.card (Face A A G)
    let Δ := Fintype.card A
    let r := Fintype.card C
    let kA := Fintype.card E
    let kB := Fintype.card F
    let scale := (3 + 4 * r) * (Nat.log 2 n + 1)
    ∃ (init : List (List (CNOT (Face A A G)))) (writer : NativePauliWriteCircuit P Q KA KB)
      (erase : List (List (CheckExtractionGate Flags (Face A A G)))),
      CNOT.ValidLayers init ∧
      (∀ layer ∈ erase, layer.Pairwise (fun g h => Disjoint g.wires h.wires)) ∧
      nativeScheduledThermalUnitary P Q KA KB init writer erase =
        (TensorProduct.mk ℂ (Qubit.QubitRegister Flags) Data (ket Flags 0)).comp
          (nativeSyndromeUnitary P Q KA KB).toLinearEquiv.toLinearMap ∧
      Nat.card (systematicXSites P Q) + init.flatten.length + writer.gateCount + erase.flatten.length ≤
        thermalGateConstant Δ r kA kB * scale * n ∧
      1 + init.length + writer.depth + erase.length ≤ thermalDepthConstant Δ r kA kB * scale ∧
      Fintype.card Flags ≤ 10 * n

/-- At fixed local degree the actual gate schedule has `O(n log n)`
size, `O(log n)` depth, and at most `10n` nonoutput wires. -/
theorem exists_nativeLogarithmicThermalCircuit (hG : IsPGroup 2 G) (V : Subgroup G)
    (hV : ∀ e : V, e ^ 2 = 1) (hIndex : Nat.card (G ⧸ V) ≤ Nat.log 2 (Nat.card G)) :
    HasNativeLogarithmicThermalCircuit P Q KA KB := by
  unfold HasNativeLogarithmicThermalCircuit
  let n := Fintype.card (Face A A G)
  let Δ := Fintype.card A
  let r := Fintype.card C
  let kA := Fintype.card E
  let kB := Fintype.card F
  let g := Fintype.card G
  let cU := r * r * Δ
  let cV := r * (Δ - r) * Δ
  obtain ⟨j, hj, hlog⟩ := exists_logarithmic_inversePeriod V hV hIndex r
  let T := 2 ^ j
  obtain ⟨init, hv, hi, hgi, hdi⟩ := exists_systematicEncodingCircuit P Q hG j j hj hj
  obtain ⟨writer, hgw, hdw⟩ := exists_nativePauliWriteCircuit P Q KA KB hG j j hj hj
  obtain ⟨erase, he, hsem, hge, hde⟩ := exists_nativeScheduledWriteErase P Q KA KB writer
  have hn : n = Δ ^ 2 * g := by simp only [n, Δ, g, Fintype.card_prod, pow_two, mul_assoc]
  have hgn : g ≤ n := by
    rw [hn]
    exact Nat.le_mul_of_pos_left _ (pow_pos Fintype.card_pos _)
  change T ≤ 2 + 4 * r * Nat.log 2 (Nat.card G) at hlog
  rw [Nat.card_eq_fintype_card] at hlog
  have hscale : T + 1 ≤ (3 + 4 * r) * (Nat.log 2 n + 1) := by
    calc
      _ ≤ 4 * r * Nat.log 2 n + 3 := by
        have hp := Nat.mul_le_mul_left (4 * r) (Nat.log_mono_right (b := 2) hgn)
        change T ≤ 2 + 4 * r * Nat.log 2 g at hlog
        omega
      _ ≤ _ := by simpa only [add_comm (4 * r) 3] using linearPeriod_le (4 * r) 3 (Nat.log 2 n)
  refine ⟨init, writer, erase, hv, he, (nativeScheduledThermalUnitary_eq P Q KA KB init writer erase hi).trans hsem,
    ?_, ?_, nativeScheduledCleanWires_le P Q KA KB⟩
  · have hp : (P.inverseProgram T).gateCount ≤ (4 * T * cU + 2 * cV + 2 * r) * g := (P.inverseProgram_resources T).1
    have hq : (Q.inverseProgram T).gateCount ≤ (4 * T * cU + 2 * cV + 2 * r) * g := (Q.inverseProgram_resources T).1
    have hinit : init.flatten.length ≤ 2 * Δ * (Δ ^ 2 + 4 * T * cU + 2 * cV + 2 * r) * g := by
      refine hgi.trans ?_
      calc
        _ ≤ (Δ * ((4 * T * cU + 2 * cV + 2 * r) * g) + (Δ * g) * (Δ * Δ)) +
            (Δ * ((4 * T * cU + 2 * cV + 2 * r) * g) + (Δ * g) * (Δ * Δ)) :=
          Nat.add_le_add (Nat.add_le_add_right (Nat.mul_le_mul_left _ hp) _)
            (Nat.add_le_add_right (Nat.mul_le_mul_left _ hq) _)
        _ = _ := by ring
    have hhad : Nat.card (systematicXSites P Q) ≤ Δ ^ 2 * g := by
      calc
        _ ≤ Nat.card (Face A A G) := Nat.card_le_card_of_injective _ Subtype.val_injective
        _ = n := Nat.card_eq_fintype_card
        _ = _ := hn
    have hE : erase.flatten.length ≤ (Δ ^ 2 + 2) * Δ ^ 2 * g := by
      have hs : Fintype.card Σs ≤ n := by have hh := nativeSyndromeInput_card P Q KA KB; omega
      calc
        _ ≤ (Δ ^ 2 + 2) * Fintype.card Σs := by simpa only [pow_two] using hge
        _ ≤ (Δ ^ 2 + 2) * n := Nat.mul_le_mul_left _ hs
        _ = _ := by rw [hn, mul_assoc]
    have hwrite : writer.gateCount ≤ (8 * r * Δ * (kA + kB) +
        8 * Δ * (endpointGateConstant Δ r * (T + 1)) + 2 * Δ ^ 2) * g := by
      let b := endpointGateConstant Δ r * (T + 1) * g
      refine hgw.trans ?_
      calc
        _ ≤ 2 * (2 * (2 * (r * (Δ * kB * g)) + Δ * b) +
            2 * (2 * (r * (Δ * kA * g)) + Δ * b)) + 2 * n := by
          apply Nat.add_le_add_right
          apply Nat.mul_le_mul_left
          apply Nat.add_le_add
          · exact Nat.mul_le_mul_left 2 (Nat.add_le_add_left (Nat.mul_le_mul_left Δ (P.syndromeEndpointGateBound_le T)) _)
          · exact Nat.mul_le_mul_left 2 (Nat.add_le_add_left (Nat.mul_le_mul_left Δ (Q.syndromeEndpointGateBound_le T)) _)
        _ = _ := by rw [hn]; dsimp only [b]; ring
    let a := 8 * Δ * cU + 8 * Δ * endpointGateConstant Δ r
    let b := Δ ^ 2 + 2 * Δ * (Δ ^ 2 + 2 * cV + 2 * r) + 8 * r * Δ * (kA + kB) +
      8 * Δ * endpointGateConstant Δ r + 2 * Δ ^ 2 + (Δ ^ 2 + 2) * Δ ^ 2
    calc
      _ ≤ Δ ^ 2 * g + 2 * Δ * (Δ ^ 2 + 4 * T * cU + 2 * cV + 2 * r) * g +
          (8 * r * Δ * (kA + kB) + 8 * Δ * (endpointGateConstant Δ r * (T + 1)) + 2 * Δ ^ 2) * g +
          (Δ ^ 2 + 2) * Δ ^ 2 * g := Nat.add_le_add (Nat.add_le_add (Nat.add_le_add hhad hinit) hwrite) hE
      _ = (a * T + b) * g := by dsimp only [a, b]; ring
      _ ≤ thermalGateConstant Δ r kA kB * (T + 1) * g := by
        have h : a + b = thermalGateConstant Δ r kA kB := by
          unfold a b thermalGateConstant cU cV
          ring
        rw [← h]
        exact Nat.mul_le_mul_right _ (linearPeriod_le a b T)
      _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul_left _ hscale) hgn
  · have hp : (P.inverseProgram T).length ≤ 4 * T * cU + 2 * cV + 2 := (P.inverseProgram_resources T).2
    have hq : (Q.inverseProgram T).length ≤ 4 * T * cU + 2 * cV + 2 := (Q.inverseProgram_resources T).2
    have hinit : init.length ≤ 2 * Δ ^ 2 + 16 * T * cU + 8 * (cV + 1) := by
      refine hdi.trans ?_
      calc
        _ ≤ (2 * (4 * T * cU + 2 * cV + 2) + Δ * Δ) + (2 * (4 * T * cU + 2 * cV + 2) + Δ * Δ) :=
          Nat.add_le_add (Nat.add_le_add_right (Nat.mul_le_mul_left _ hp) _)
            (Nat.add_le_add_right (Nat.mul_le_mul_left _ hq) _)
        _ = _ := by ring
    have hwrite : writer.depth ≤ 8 * Δ * (kA + kB) +
        8 * (endpointDepthConstant Δ r * (T + 1)) + 2 := by
      let b := endpointDepthConstant Δ r * (T + 1)
      refine hdw.trans ?_
      calc
        _ ≤ 2 * (2 * (2 * (Δ * kB) + b) + 2 * (2 * (Δ * kA) + b)) + 2 := by
          apply Nat.add_le_add_right
          apply Nat.mul_le_mul_left
          apply Nat.add_le_add
          · exact Nat.mul_le_mul_left 2 (Nat.add_le_add_left (P.syndromeEndpointDepthBound_le T) _)
          · exact Nat.mul_le_mul_left 2 (Nat.add_le_add_left (Q.syndromeEndpointDepthBound_le T) _)
        _ = _ := by dsimp only [b]; ring
    let dErase := (Δ ^ 2 + 2) * (Δ ^ 2 * (2 * kA * r + 2 * r * kB) + 1)
    have hErase : erase.length ≤ dErase := by simpa only [dErase, pow_two] using hde
    let a := 16 * cU + 8 * endpointDepthConstant Δ r
    let b := 1 + 2 * Δ ^ 2 + 8 * (cV + 1) + 8 * Δ * (kA + kB) + 8 * endpointDepthConstant Δ r + 2 + dErase
    calc
      _ ≤ 1 + (2 * Δ ^ 2 + 16 * T * cU + 8 * (cV + 1)) +
          (8 * Δ * (kA + kB) + 8 * (endpointDepthConstant Δ r * (T + 1)) + 2) + dErase :=
        Nat.add_le_add (Nat.add_le_add (Nat.add_le_add_left hinit _) hwrite) hErase
      _ = a * T + b := by dsimp only [a, b]; ring
      _ ≤ thermalDepthConstant Δ r kA kB * (T + 1) := by
        have h : a + b ≤ thermalDepthConstant Δ r kA kB := by
          unfold a b thermalDepthConstant cU cV dErase
          omega
        exact (linearPeriod_le a b T).trans (Nat.mul_le_mul_right _ h)
      _ ≤ _ := Nat.mul_le_mul_left _ hscale

end

end QLDPCEncoding
