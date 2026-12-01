import QLDPCEncoding.PhysicalCNOT
import QuantumAlg.Core.Base.WireAddress
import Mathlib.Data.Nat.Bitwise

/-!
# Agreement with Lean-QuantumAlg's physical wire addresses

The emitted circuit can be interpreted on the big-endian integer
computational basis of Lean-QuantumAlg. Decoding the address agrees
with the original binary program on every basis label.
-/

namespace QLDPCEncoding

open QuantumAlg.WireAddress

private def bitOfBool (b : Bool) : Bit := if b then 1 else 0

private theorem bitOfBool_injective : Function.Injective bitOfBool := by
  rintro (_ | _) (_ | _) h <;> first | rfl | exact False.elim (by simpa [bitOfBool] using h)

def decodeAddress {n : ℕ} (state : Fin (2 ^ n)) : Bits (Fin n) :=
  fun i => bitOfBool (state.val.testBit (bitIndex i).val)

theorem decodeAddress_injective (n : ℕ) : Function.Injective (decodeAddress (n := n)) := by
  intro x y h
  apply Fin.ext
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < n
  · let wire := littleEndianWire (⟨i, hi⟩ : Fin n)
    have hx := bitOfBool_injective (congrFun h wire)
    simpa [wire] using hx
  · have hpow : 2 ^ n ≤ 2 ^ i := Nat.pow_le_pow_right (by decide) (Nat.le_of_not_lt hi)
    rw [Nat.testBit_eq_false_of_lt (x.isLt.trans_le hpow),
      Nat.testBit_eq_false_of_lt (y.isLt.trans_le hpow)]

/-- Reindex between the two libraries' computational-basis representations. -/
noncomputable def addressEquiv (n : ℕ) : Fin (2 ^ n) ≃ Bits (Fin n) :=
  Equiv.ofBijective decodeAddress <| (Fintype.bijective_iff_injective_and_card _).mpr
    ⟨decodeAddress_injective n, by simp [Fintype.card_fun, ZMod.card]⟩

theorem decodeAddress_cnot {n : ℕ} (gate : CNOT (Fin n)) (s : Fin (2 ^ n)) :
    decodeAddress (cnotMap gate.control gate.target s) = gate.apply (decodeAddress s) := by
  funext i
  cases hc : s.val.testBit (bitIndex gate.control).val with
  | false => simp [cnotMap, hc, CNOT.apply, decodeAddress, bitOfBool]
  | true =>
    by_cases hi : gate.target = i
    · subst i
      simp only [cnotMap, hc, if_true, CNOT.apply, decodeAddress, bit_flipBit_self]
      cases ht : s.val.testBit (bitIndex gate.target).val <;>
        simp [bitOfBool, ht, bit_add_self]
    · simp [cnotMap, hc, CNOT.apply, decodeAddress, bit_flipBit_of_ne hi, hi]

/-- Interpret each physical CNOT using Lean-QuantumAlg's address action. -/
def runAddresses {n : ℕ} (gates : List (CNOT (Fin n))) (s : Fin (2 ^ n)) : Fin (2 ^ n) :=
  gates.foldl (fun x g => cnotMap g.control g.target x) s

theorem decodeAddress_run {n : ℕ} (gates : List (CNOT (Fin n))) (s : Fin (2 ^ n)) :
    decodeAddress (runAddresses gates s) = CNOT.run gates (decodeAddress s) := by
  induction gates generalizing s with
  | nil => rfl
  | cons g gs ih =>
    exact (ih (cnotMap g.control g.target s)).trans
      (congrArg (CNOT.run gs) (decodeAddress_cnot g s))

namespace CNOT

def reindex {W T : Type*} (e : W ≃ T) (gate : CNOT W) : CNOT T :=
  embed e.toEmbedding gate

theorem run_reindex {W T : Type*} [DecidableEq W] [DecidableEq T]
    (e : W ≃ T) (gates : List (CNOT W)) (s : Bits T) :
    CNOT.run (gates.map (reindex e)) s ∘ e = CNOT.run gates (s ∘ e) :=
  run_embed e.toEmbedding gates s

end CNOT

namespace CNOTProgram

/-- The lifted gate schedule agrees with the compiled program under an
arbitrary bijective numbering of its physical wires. -/
theorem run_emit_addressed {I J : Type} [Fintype J] [DecidableEq I] [DecidableEq J]
    {n : ℕ} (number : Wires I J ≃ Fin n) (p : CNOTProgram I J) (s : Fin (2 ^ n)) :
    decodeAddress (runAddresses (p.emit.flatten.map (CNOT.reindex number)) s) ∘ number =
      wirePermutation p (decodeAddress s ∘ number) := by
  rw [decodeAddress_run, CNOT.run_reindex, run_emit]

end CNOTProgram

end QLDPCEncoding
