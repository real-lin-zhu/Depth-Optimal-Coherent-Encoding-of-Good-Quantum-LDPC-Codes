import QLDPCEncoding.BinaryRead
import QLDPCEncoding.EliminationWork

namespace QLDPCEncoding.BinaryKernelElimination
open BinaryAddress TailEvaluation

/-- Allow an n-bit counter, a one-bit column entry or an entire n-bit
column. A free index is represented in at most n+1 unary cells. -/
def accessBudget (n : ℕ) := n+readBudget n n (n+1)

variable {n k : ℕ} {X : Type}

def access (n : ℕ) (p : ℕ) (v : Vector X k) (i : Fin k) (h : k ≤ n) : Counted X :=
  let t := vectorRead n (digits n i.val) v p
  have ht : t.value = some v[i.val] :=
    (vectorRead_spec n v p i (h.trans Nat.lt_two_pow_self.le)).1
  ⟨t.value.get (by rw [ht]; rfl),n+t.work⟩

theorem access_spec (p : ℕ) (v : Vector X k) (i : Fin k) (h : k ≤ n) (hp : p ≤ n+1) :
    (access n p v i h).value = v[i.val] ∧ (access n p v i h).work ≤ accessBudget n := by
  obtain ⟨he,hb⟩ := vectorRead_spec n v p i (h.trans Nat.lt_two_pow_self.le)
  constructor
  · simp [access,he]
  · apply Nat.add_le_add_left
    apply hb.trans
    unfold readBudget
    gcongr

def readBit (v : Word n) (i : Fin n) := (access n 1 v i le_rfl).value

theorem readBit_eq (v : Word n) (i : Fin n) : readBit v i = v[i.val] :=
  (access_spec 1 v i le_rfl (by omega)).1

def dotScan (a b : Word n) : Bit :=
  ((List.finRange n).map fun j => readBit a j * readBit b j).sum

theorem dotScan_eq (a b : Word n) : dotScan a b = pairing a b := by
  simp only [dotScan,readBit_eq,pairing,word]

def pivotScan (v : Vector Bit k) (h : k ≤ n) :=
  (List.finRange k).find? fun i => decide ((access n 1 v i h).value ≠ 0)

theorem pivotScan_eq (v : Vector Bit k) (h : k ≤ n) :
    pivotScan v h = Fin.find? (fun i : Fin k => decide (v[i.val] ≠ 0)) := by
  simp only [pivotScan,Fin.find?_eq_find?_finRange,(access_spec 1 v _ h (by omega)).1]

def erasedScan (table : Columns n (k+1)) (values : Vector Bit (k+1)) (p : Fin (k+1))
    (h : k+1 ≤ n) : Columns n k :=
  Vector.ofFn fun i =>
    let j := p.succAbove i
    let a := (access n n table j h).value
    let b := (access n n table p h).value
    let c := (access n 1 values j h).value
    Vector.ofFn fun x => readBit a x - c * readBit b x

theorem erasedScan_eq (table : Columns n (k+1)) (values : Vector Bit (k+1)) (p : Fin (k+1))
    (h : k+1 ≤ n) : erasedScan table values p h = erasePivot table values p := by
  simp only [erasedScan,readBit_eq,(access_spec n table _ h (by omega)).1,
    (access_spec 1 values _ h (by omega)).1,erasePivot]

end QLDPCEncoding.BinaryKernelElimination
