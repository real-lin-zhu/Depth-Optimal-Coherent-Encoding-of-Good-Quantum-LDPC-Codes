import QLDPCEncoding.TerminalLayers
import QLDPCEncoding.MaskScan

namespace QLDPCEncoding.AdditiveFFT
open TailEvaluation

def scanMasks (d : ℕ) := do
  let xs ← bitMasks d
  Counted.scan xs (Suffix.maskFromBits d)

theorem scanMasks_spec (d : ℕ) :
    (scanMasks d).value = masks d ∧
    (scanMasks d).work ≤ 1+2^d*(d*(d+1)+4*d+5) := by
  have ht := Counted.scan_work_le (bitMasks d).value (Suffix.maskFromBits d)
    (d*(d+1)+2*d+2) (fun _ _ => le_rfl)
  rw [show (bitMasks d).value.length = 2^d by rw [(bitMasks_spec d).1]; simp] at ht
  rw [scanMasks,Counted.bind_work,Counted.bind_value,Counted.scan_value]
  exact ⟨bitMasks_eq d,(Nat.add_le_add (bitMasks_spec d).2 ht).trans_eq (by ring)⟩

variable {d : ℕ}

def selectFrom (xs : List (Finset (Fin d))) (P : Finset (Fin d) → Prop) [DecidablePred P] :
    List {s // P s} :=
  xs.filterMap fun s => if h : P s then some ⟨s,h⟩ else none

/-- Cache all masks. Each stage scans them once for the presence of
one variable. The injection tests the degree. Reserve d reads for a
test and two d-bit endpoints for each candidate in each layer. -/
def generateLeaf (d r : ℕ) : Counted (List (List (CNOT (LeafWire d r)))) := do
  let xs ← scanMasks d
  let transform := (List.finRange d).reverse.map fun i =>
    localCopy (position i) (selectFrom xs (fun s => i ∉ s))
  let put := localCopy (injectLeaf d r) (selectFrom xs (fun s => s.card ≤ r))
  let L := CNOT.embedLayers (leafOut d r) (CNOT.reverseLayers transform) ++
    [put] ++ CNOT.embedLayers (leafOut d r) transform
  (⟨L,(2*d+1)*(xs.length*(3*d+5)+1)⟩ : Counted _)

theorem generateLeaf_spec (d r : ℕ) :
    (generateLeaf d r).value = leafLayers d r ∧
    (generateLeaf d r).work ≤ 2^d*(10*(d+2)^2) := by
  rw [generateLeaf,Counted.bind_work,Counted.bind_value,(scanMasks_spec d).1]
  refine ⟨rfl,(Nat.add_le_add_right (scanMasks_spec d).2 _).trans ?_⟩
  dsimp only
  rw [show (masks d).length = 2^d by simp [masks]]
  have h : 1 ≤ (2:ℕ)^d := Nat.one_le_two_pow
  nlinarith [Nat.mul_le_mul_left d h]

end QLDPCEncoding.AdditiveFFT
