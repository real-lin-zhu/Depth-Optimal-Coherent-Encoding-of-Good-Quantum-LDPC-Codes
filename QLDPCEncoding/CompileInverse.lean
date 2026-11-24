import QLDPCEncoding.BorrowedInverse
import QLDPCEncoding.CNOTProgram
import Mathlib.Tactic.Ring

/-!
# Inverse addition as a layered CNOT circuit

The bank exchange is a change of names in the layer generator. Consequently
the circuit counts the matchings for the sparse additions and pays no
physical SWAP cost for a bank exchange.
-/

namespace QLDPCEncoding
namespace CNOTProgram

variable {I J : Type*} [Fintype J] [DecidableEq J]

private def bankName : ℕ → Bool
  | 0 => false
  | t + 1 => !(bankName t)

private def orient (swap : Bool) (w : Bits J × Bits J) : Bits J × Bits J :=
  if swap then w.swap else w

private def roundLayers (U : SparseLayers J J) : ℕ → CNOTProgram I J
  | 0 => []
  | t + 1 => roundLayers U t ++ U.map (Layer.bank (bankName t))

private theorem run_roundLayers (U : SparseLayers J J) (t : ℕ)
    (x : Bits I) (y : Bits J) (w : Bits J × Bits J) :
    run (roundLayers U t) (x, y, w) =
      (x, y, orient (bankName t) (traverse U.linear t w)) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [roundLayers, run_append, ih, traverse, LinearEquiv.trans_apply]
    generalize (traverse U.linear t) w = v
    rcases v with ⟨a, b⟩
    cases h : bankName t <;>
      simp [bankName, h, orient, run_banks, Prod.swap]

private theorem run_reverse_roundLayers (U : SparseLayers J J) (t : ℕ)
    (x : Bits I) (y : Bits J) (w : Bits J × Bits J) :
    run (roundLayers U t).reverse (x, y, orient (bankName t) w) =
      (x, y, (traverse U.linear t).symm w) := by
  have h := run_reverse_run (roundLayers U t) (x, y, (traverse U.linear t).symm w)
  rwa [run_roundLayers, LinearEquiv.apply_symm_apply] at h

private theorem run_reverse_loads (V : SparseLayers I J)
    (x : Bits I) (y a b : Bits J) :
    run (V.map Layer.load).reverse (x, y, a, b) = (x, y, a + V.linear x, b) := by
  have h := run_reverse_run (V.map Layer.load) (x, y, a + V.linear x, b)
  simpa [add_assoc, binary_add_self] using h

private theorem read_oriented (flip : Bool) (x : Bits I) (y : Bits J)
    (w : Bits J × Bits J) :
    (Layer.read flip).apply (x, y, orient flip w) = (x, y + w.2, orient flip w) := by
  rcases w with ⟨a, b⟩
  cases flip <;> simp [orient, Layer.apply, Prod.swap]

private def pass (U : SparseLayers J J) (V : SparseLayers I J) (T : ℕ) :
    CNOTProgram I J :=
  let loads := V.map Layer.load
  let rounds := roundLayers U T
  loads ++ rounds ++ [.read (bankName T)] ++ rounds.reverse ++ loads.reverse

private theorem run_pass (U : SparseLayers J J) (V : SparseLayers I J) (T : ℕ)
    (x : Bits I) (y : Bits J) (w : Bits J × Bits J) :
    run (pass U V T) (x, y, w) =
      (x, readPass (traverse U.linear T) (V.linear x) y w) := by
  rcases w with ⟨a, b⟩
  simp only [pass, run_append, run_loads, run_roundLayers, run_cons, run_nil,
    read_oriented, run_reverse_roundLayers]
  rw [run_reverse_loads]
  simp [readPass, LinearEquiv.symm_apply_apply, Prod.mk_add_mk, add_zero]

/-- Compile the loaded and unloaded passes to physical CNOT matchings. -/
def inverseAdder (U : SparseLayers J J) (V : SparseLayers I J) (T : ℕ) : CNOTProgram I J :=
  pass U V T ++ pass U [] T

theorem run_inverseAdder (U : SparseLayers J J) (V : SparseLayers I J) (T : ℕ)
    (x : Bits I) (y : Bits J) (w : Bits J × Bits J) :
    run (inverseAdder U V T) (x, y, w) = (x, borrowedAdd U.linear T (V.linear x) y w) := by
  rw [inverseAdder, run_append, run_pass, run_pass]
  rfl

/-- The compiled circuit evaluates the original pivot inverse on arbitrary
input, target, and work values. The sparse schedules realize (NM) and (NW). -/
theorem run_inverseAdder_exact (M N : Bits J ≃ₗ[Bit] Bits J)
    (W : Bits I →ₗ[Bit] Bits J) (U : SparseLayers J J) (V : SparseLayers I J) (j : ℕ)
    (hU : U.linear = N.toLinearMap * M.toLinearMap)
    (hV : V.linear = N.toLinearMap.comp W)
    (hperiod : U.linear ^ (2 ^ j : ℕ) = 1)
    (x : Bits I) (y : Bits J) (w : Bits J × Bits J) :
    run (inverseAdder U V (2 ^ j)) (x, y, w) = (x, y + M.symm (W x), w) := by
  rw [run_inverseAdder, hV, LinearMap.comp_apply, hU]
  rw [hU] at hperiod
  exact congrArg (Prod.mk x) (borrowedInverse M N W j hperiod x y w)

private theorem gateCount_roundLayers (U : SparseLayers J J) (T : ℕ) :
    gateCount (roundLayers (I := I) U T) = T * U.gateCount := by
  induction T with
  | zero => simp [roundLayers, gateCount]
  | succ t ih => simp [roundLayers, ih, Nat.succ_mul]

private theorem length_roundLayers (U : SparseLayers J J) (T : ℕ) :
    (roundLayers (I := I) U T).length = T * U.length := by
  induction T with
  | zero => simp [roundLayers]
  | succ t ih => simp [roundLayers, ih, Nat.succ_mul]

/-- Appendix D's gate count with the supplied matching decompositions. -/
theorem gateCount_inverseAdder (U : SparseLayers J J) (V : SparseLayers I J) (T : ℕ) :
    gateCount (inverseAdder U V T) =
      4 * T * U.gateCount + 2 * V.gateCount + 2 * Fintype.card J := by
  simp [inverseAdder, pass, gateCount_roundLayers, Layer.gateCount]
  ring

/-- Each matching is one layer, including the two readouts. -/
theorem depth_inverseAdder (U : SparseLayers J J) (V : SparseLayers I J) (T : ℕ) :
    (inverseAdder U V T).length = 4 * T * U.length + 2 * V.length + 2 := by
  simp only [inverseAdder, pass, List.length_append, List.length_reverse, List.length_map,
    length_roundLayers, List.length_cons, List.length_nil, Nat.zero_add]
  ring

end CNOTProgram
end QLDPCEncoding
