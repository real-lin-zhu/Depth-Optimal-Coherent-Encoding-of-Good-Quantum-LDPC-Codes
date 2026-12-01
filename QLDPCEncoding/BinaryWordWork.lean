import Init.Data.BitVec.Bitblast
import QLDPCEncoding.Counted

/-!
# Counted arithmetic on fixed-width binary words

Addition and subtraction run one ripple carry pass. Multiplication
adds successive shifted partial products, truncating at the word width.
The charges cover bit reads, gates and writes. The state records those
charges independently of the integer indices that control the scans.
-/

namespace QLDPCEncoding.BinaryWordWork

variable {w : Nat}

/-- Write one bit per position, charging the stated read work and the write. -/
def tabulate (readWork : Nat) (read : Fin w → Bool) : Counted (BitVec w) :=
  let out := BitVec.iunfoldr (fun i (work : Nat) => (work + (readWork + 1), read i)) 0
  ⟨out.2, out.1⟩

theorem tabulate_spec (readWork : Nat) (read : Fin w → Bool) (output : BitVec w)
    (h : ∀ i : Fin w, read i = output[i.val]) :
    tabulate readWork read = ⟨output, (readWork + 1) * w⟩ := by
  unfold tabulate
  rw [BitVec.iunfoldr_replace (fun i => (readWork + 1) * i) output 0 rfl
    (fun i => by simp only [Nat.mul_succ, h])]

theorem tabulate_work (readWork : Nat) (read : Fin w → Bool) :
    (tabulate readWork read).work = (readWork + 1) * w := by
  apply BitVec.iunfoldr.fst_eq (fun i => (readWork + 1) * i) 0 rfl
  intro i
  exact (Nat.mul_succ ..).symm

def addSub (subtract : Bool) (x y : BitVec w) : Counted (BitVec w) :=
  let output := BitVec.iunfoldr (fun i (state : Bool × Nat) =>
    let yi := y.getLsbD i.val
    let result := BitVec.adcb (x.getLsbD i.val) (if subtract then !yi else yi) state.1
    ((result.1, state.2 + 12), result.2)) (subtract, 0)
  ⟨output.2, output.1.2⟩

private theorem addSub_spec (subtract : Bool) (x y : BitVec w) :
    let other := if subtract then ~~~y else y
    let value := x + other + (BitVec.ofBool subtract).setWidth w
    addSub subtract x y = ⟨value, 12 * w⟩ := by
  dsimp only
  let other := if subtract then ~~~y else y
  let value := x + other + (BitVec.ofBool subtract).setWidth w
  let state (i : Nat) := (BitVec.carry i x other subtract, 12 * i)
  have hstep (i : Fin w) :
      BitVec.adcb (x.getLsbD i.val) (if subtract then !(y.getLsbD i.val) else y.getLsbD i.val)
        (state i.val).1 = ((state (i.val + 1)).1, value[i.val]) := by
    have hOther : (if subtract then !(y.getLsbD i.val) else y.getLsbD i.val) = other.getLsbD i.val := by
      cases subtract <;> simp [other, i.isLt]
    rw [hOther]
    simp only [state, value, BitVec.adcb, BitVec.carry_succ,
      BitVec.getElem_add_add_bool i.isLt, BitVec.getLsbD_eq_getElem, i.isLt]
  have h := BitVec.iunfoldr_replace (w := w)
    (f := fun i (p : Bool × Nat) =>
      let s := BitVec.adcb (x.getLsbD i.val)
        (if subtract then !(y.getLsbD i.val) else y.getLsbD i.val) p.1
      ((s.1, p.2 + 12), s.2))
    state value (subtract, 0) (by simp [state]) (fun i => by
      rw [hstep]
      simp only [state, Nat.mul_succ])
  unfold addSub
  rw [h]

theorem addSub_value (subtract : Bool) (x y : BitVec w) :
    (addSub subtract x y).value = if subtract then x - y else x + y := by
  cases subtract with
  | false => simp [addSub_spec]
  | true =>
    simp only [addSub_spec, if_true]
    rw [BitVec.sub_eq_add_neg, BitVec.neg_eq_not_add, BitVec.add_assoc]
    congr 1
    apply BitVec.eq_of_toNat_eq
    simp

theorem addSub_work (subtract : Bool) (x y : BitVec w) :
    (addSub subtract x y).work = 12 * w := by
  rw [addSub_spec]

private def partialProduct (x y : BitVec w) (shift : Nat) : Counted (BitVec w) :=
  let active := y.getLsbD shift
  let out := BitVec.iunfoldr (fun i (work : Nat) =>
    (work + 4, active && (if shift ≤ i.val then x.getLsbD (i.val - shift) else false))) 0
  ⟨out.2, out.1 + 1⟩

private theorem partialProduct_spec (x y : BitVec w) (shift : Nat) :
    partialProduct x y shift = ⟨if y.getLsbD shift then x <<< shift else 0, 4 * w + 1⟩ := by
  let value := if y.getLsbD shift then x <<< shift else 0
  have h := BitVec.iunfoldr_replace (w := w)
    (f := fun i (work : Nat) =>
      (work + 4, y.getLsbD shift && (if shift ≤ i.val then x.getLsbD (i.val - shift) else false)))
    (fun i => 4 * i) value 0 rfl (fun i => by
      simp only [Nat.mul_succ, value]
      rw [← BitVec.getLsbD_eq_getElem i.isLt]
      by_cases hy : y.getLsbD shift
      · rw [if_pos hy, hy, Bool.true_and, BitVec.getLsbD_shiftLeft]
        by_cases hi : shift ≤ i.val <;> simp [hi, i.isLt]
      · simp [hy])
  simp only [partialProduct, h, value]

private def partialSum (x y : BitVec w) : Nat → Counted (BitVec w)
  | 0 => partialProduct x y 0
  | i + 1 => do
    let s ← partialSum x y i
    let p ← partialProduct x y (i + 1)
    addSub false s p

private theorem partialSum_value (x y : BitVec w) (i : Nat) :
    (partialSum x y i).value = BitVec.mulRec x y i := by
  induction i with
  | zero => simp [partialSum, partialProduct_spec, BitVec.mulRec]
  | succ i ih =>
    simp only [partialSum, Counted.bind_value, addSub_value, Bool.false_eq_true, if_false, ih,
      partialProduct_spec, BitVec.mulRec_succ_eq]

private theorem partialSum_work (x y : BitVec w) (i : Nat) :
    (partialSum x y i).work = (4 * w + 1) + i * (16 * w + 1) := by
  induction i with
  | zero => simp [partialSum, partialProduct_spec]
  | succ i ih =>
    simp only [partialSum, Counted.bind_work, ih, partialProduct_spec, addSub_work, Nat.succ_mul]
    omega

def multiply (x y : BitVec w) : Counted (BitVec w) := partialSum x y w

theorem multiply_value (x y : BitVec w) : (multiply x y).value = x * y :=
  (partialSum_value x y w).trans BitVec.mul_eq_mulRec.symm

theorem multiply_work (x y : BitVec w) : (multiply x y).work = (4 * w + 1) + w * (16 * w + 1) :=
  partialSum_work x y w

theorem multiply_work_le (x y : BitVec w) : (multiply x y).work ≤ 17 * (w + 1) ^ 2 := by
  rw [multiply_work, Nat.pow_two]
  have h : 4 * w + 1 ≤ 17 * (w + 1) := by omega
  have hi : 16 * w + 1 ≤ 17 * (w + 1) := by omega
  calc
    _ ≤ 17 * (w + 1) + w * (17 * (w + 1)) := Nat.add_le_add h (Nat.mul_le_mul_left _ hi)
    _ = _ := by rw [Nat.add_comm, ← Nat.succ_mul, Nat.mul_left_comm]

end QLDPCEncoding.BinaryWordWork
