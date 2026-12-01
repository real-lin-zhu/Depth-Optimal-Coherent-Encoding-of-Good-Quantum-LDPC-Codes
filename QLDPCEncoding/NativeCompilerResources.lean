import QLDPCEncoding.NativeEncoderCompilation
import QLDPCEncoding.OrderedInverseResources

/-!
# Resource bounds for the emitted physical gate lists

The counts apply to the output of the executable compiler. Translation,
readout, and local gate lists are bounded before decoding the addresses.
-/

namespace QLDPCEncoding.NativeEncoderCompilation

open CNOTProgram OrderedNativeEncoder

def translationLayerBound (labels rows inputs period : ℕ) : ℕ :=
  4 * period * (rows * rows * labels) + 2 * (rows * inputs * labels)

variable {A B C D X K K' : Type} {n nA nB k k' : ℕ}
  [Fintype A] [Fintype B] [Fintype C] [Fintype D]
  [DecidableEq A] [DecidableEq B] [DecidableEq X]

theorem emitLocalInverse_bounds (localData : LocalInverseData A C)
    (data : InverseListingData A C ↥localData.layout.inputLabels X) (order : Fin n ≃ X)
    (mul : X → X → X) (inv : X → X) (right : Bool) (T : ℕ) :
    let output := emitLocalInverse localData data order mul inv right T
    let rounds := translationLayerBound data.labelCount data.rowCount data.inputCount T
    output.length ≤ rounds + 2 ∧ output.flatten.length ≤ n * (rounds + 2 * data.rowCount) :=
  OrderedInverseCircuit.emitNativeInverse_bounds data.rowOrder data.inputOrder data.labelOrder order
    data.generator localData.flip data.normalizer localData.check
    (localData.localChange.submatrix id localData.layout.second)
    (localData.localChange.submatrix id Subtype.val) mul inv right T

theorem emitFromLocal_bounds (leftData : LocalInverseData A C) (rightData : LocalInverseData B D)
    (left : InverseListingData A C ↥leftData.layout.inputLabels X)
    (right : InverseListingData B D ↥rightData.layout.inputLabels X)
    (addresses : Fin n ≃ X) (mul : X → X → X) (inv : X → X) (jA jB : ℕ)
    (leftFibers : Fin nA ≃ B × X) (rightFibers : Fin nB ≃ A × X)
    (rowOrder : Fin k ≃ K) (rowPair : K × Bool ≃ B)
    (colOrder : Fin k' ≃ K') (colPair : K' × Bool ≃ A)
    (leftGates : List (CNOT A)) (rightGates : List (CNOT B)) :
    let output := emitFromLocal leftData rightData left right addresses mul inv jA jB
      leftFibers rightFibers rowOrder rowPair colOrder colPair leftGates rightGates
    let l := translationLayerBound left.labelCount left.rowCount left.inputCount (2 ^ jA)
    let r := translationLayerBound right.labelCount right.rowCount right.inputCount (2 ^ jB)
    output.1.length ≤ left.labelCount * right.labelCount * n ∧
    output.2.length ≤ 2 * (l + 2) + leftGates.length + 2 * (r + 2) + rightGates.length ∧
    output.2.flatten.length ≤ 2 * k * (n * (l + 2 * left.rowCount)) + nA * leftGates.length +
      2 * k' * (n * (r + 2 * right.rowCount)) + nB * rightGates.length := by
  have hL := emitLocalInverse_bounds leftData left addresses mul inv false (2 ^ jA)
  have hR := emitLocalInverse_bounds rightData right addresses mul inv true (2 ^ jB)
  refine ⟨emitHadamardsFromLayout_length_le leftData.layout rightData.layout
    left.labelOrder right.labelOrder addresses, ?_, ?_⟩
  · change (emitCNOTsFromLayout leftData.layout rightData.layout leftFibers rightFibers
      rowOrder rowPair colOrder colPair _ _ leftGates rightGates).length ≤ _
    rw [emitCNOTsFromLayout_depth]
    exact Nat.add_le_add_right (Nat.add_le_add
      (Nat.add_le_add_right (Nat.mul_le_mul_left 2 hL.1) leftGates.length)
      (Nat.mul_le_mul_left 2 hR.1)) rightGates.length
  · change (emitCNOTsFromLayout leftData.layout rightData.layout leftFibers rightFibers
      rowOrder rowPair colOrder colPair _ _ leftGates rightGates).flatten.length ≤ _
    rw [emitCNOTsFromLayout_gateCount]
    exact Nat.add_le_add_right (Nat.add_le_add
      (Nat.add_le_add_right (Nat.mul_le_mul_left (2 * k) hL.2) (nA * leftGates.length))
      (Nat.mul_le_mul_left (2 * k') hR.2)) (nB * rightGates.length)

end QLDPCEncoding.NativeEncoderCompilation
