import QLDPCEncoding.SparseXorBlocks

/-!
# XOR circuits with one call to a smaller solver

The first circuit emits the carry wires and the core input. The second
circuit consumes the carry wires and the core output. A boundary wire
can feed the succeeding stage without adding a consumer in its own stage.
-/

namespace QLDPCEncoding

open scoped Classical

noncomputable section

structure CoreCallCircuit (I S T V W : Type) [Fintype V] [Fintype W] where
  beforeCall : XorSignalCircuit I (S ⊕ T) V
  afterCall : XorSignalCircuit (S ⊕ T) I W
  beforeFanout : ∀ u, ∃ consumers : Finset V,
    consumers.card ≤ 2 ∧ ∀ v, u ∈ beforeCall.dependency v → v ∈ consumers
  afterFanout : ∀ u, ∃ consumers : Finset W,
    consumers.card ≤ 2 ∧ ∀ v, u ∈ afterCall.dependency v → v ∈ consumers
  beforeOutputFree : ∀ j v, beforeCall.output j ∉ beforeCall.dependency v
  afterOutputFree : ∀ i w, afterCall.output i ∉ afterCall.dependency w

namespace CoreCallCircuit

variable {I S T V W : Type} [Fintype V] [Fintype W]

/-- Evaluate the two XOR circuits around a single call on the core wires. -/
def run (C : CoreCallCircuit I S T V W) (solve : Bits T → Bits T) (x : Bits I) : Bits I :=
  let rhs := C.beforeCall.outputMap x
  C.afterCall.outputMap (Sum.elim (rhs ∘ Sum.inl) (solve (rhs ∘ Sum.inr)))

/-- Count all stage vertices, including boundary terminals and copies. -/
def extraSignals (_C : CoreCallCircuit I S T V W) : ℕ := Fintype.card V + Fintype.card W

/-- Sum the stage depths beyond the depth of the solver. -/
def extraDepth (C : CoreCallCircuit I S T V W) : ℕ :=
  Finset.univ.sup C.beforeCall.level + Finset.univ.sup C.afterCall.level

variable [Fintype I] [Fintype S] [Fintype T]

open SparseXorCircuit

def ofMatrices (A : Matrix (S ⊕ T) I Bit) (B : Matrix I (S ⊕ T) Bit) {a b : ℕ}
    (ha : MatrixWeightBound A a) (hb : MatrixWeightBound B b) : CoreCallCircuit I S T (Node A) (Node B) where
  beforeCall := circuit A ha
  afterCall := circuit B hb
  beforeFanout := exists_consumer_set A
  afterFanout := exists_consumer_set B
  beforeOutputFree := output_unused A
  afterOutputFree := output_unused B

@[simp] theorem run_ofMatrices (A : Matrix (S ⊕ T) I Bit) (B : Matrix I (S ⊕ T) Bit) {a b : ℕ}
    (ha : MatrixWeightBound A a) (hb : MatrixWeightBound B b) (solve : Bits T → Bits T) (x : Bits I) :
    (ofMatrices A B ha hb).run solve x = B.mulVec (Sum.elim (A.mulVec x ∘ Sum.inl) (solve (A.mulVec x ∘ Sum.inr))) := by
  simp only [run, ofMatrices, outputMap_circuit]
  rfl

theorem extraSignals_ofMatrices_le (A : Matrix (S ⊕ T) I Bit) (B : Matrix I (S ⊕ T) Bit) {a b : ℕ}
    (ha : MatrixWeightBound A a) (hb : MatrixWeightBound B b) :
    (ofMatrices A B ha hb).extraSignals ≤
      8 * (Fintype.card I + Fintype.card S + Fintype.card T + Fintype.card (Entry A) + Fintype.card (Entry B)) := by
  unfold extraSignals
  refine (Nat.add_le_add (card_node_le A) (card_node_le B)).trans_eq ?_
  rw [Fintype.card_sum]
  ring

theorem extraDepth_ofMatrices_le (A : Matrix (S ⊕ T) I Bit) (B : Matrix I (S ⊕ T) Bit) {a b : ℕ}
    (ha : MatrixWeightBound A a) (hb : MatrixWeightBound B b) :
    (ofMatrices A B ha hb).extraDepth ≤ (2 * Nat.clog 2 (a + 1) + 1) + (2 * Nat.clog 2 (b + 1) + 1) := by
  unfold extraDepth
  exact Nat.add_le_add (Finset.sup_le (fun v _ => level_le A ha v)) (Finset.sup_le (fun v _ => level_le B hb v))

theorem extraDepth_ofMatrices_le_log (A : Matrix (S ⊕ T) I Bit) (B : Matrix I (S ⊕ T) Bit) {a b eta : ℕ}
    (ha : MatrixWeightBound A a) (hb : MatrixWeightBound B b) (heta : 0 < eta)
    (ha' : a ≤ eta + 1) (hb' : b ≤ eta + 1) :
    (ofMatrices A B ha hb).extraDepth ≤ 10 * Nat.clog 2 (eta + 1) := by
  let h := Nat.clog 2 (eta + 1)
  have hpos : 0 < h := (Nat.lt_clog_iff_pow_lt (by decide)).mpr (by rw [pow_zero]; omega)
  have hshift : Nat.clog 2 (eta + 1 + 1) ≤ h + 1 := by
    apply (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr
    rw [pow_succ]
    exact (show eta + 1 + 1 ≤ (eta + 1) * 2 by omega).trans
      (Nat.mul_le_mul_right _ (Nat.le_pow_clog (by decide : 1 < 2) (eta + 1)))
  have hA : Nat.clog 2 (a + 1) ≤ h + 1 := (Nat.clog_mono_right 2 (Nat.succ_le_succ ha')).trans hshift
  have hB : Nat.clog 2 (b + 1) ≤ h + 1 := (Nat.clog_mono_right 2 (Nat.succ_le_succ hb')).trans hshift
  exact (extraDepth_ofMatrices_le A B ha hb).trans (by omega)

end CoreCallCircuit

end

end QLDPCEncoding
