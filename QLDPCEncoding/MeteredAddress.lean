import QLDPCEncoding.AddressLevel

namespace QLDPCEncoding.AddressLevel
open AddressOps.Edge BinaryKernelElimination CayleyEdgeCoordinates
variable {I : Type} {B : AddressLevel I}

/-- Upper bounds for all calls at a level. Address comparisons,
coordinate conversions and indexed reads are charged separately
from the binary arithmetic and the recursive group operations. -/
structure Meter (B : AddressLevel I) where
  bound : ℕ
  mul : B.X → B.X → Counted B.X
  inv : B.X → Counted B.X
  label : I → Counted B.X
  mul_spec : ∀ x y, (mul x y).value = B.ops.mul x y ∧ (mul x y).work ≤ bound
  inv_spec : ∀ x, (inv x).value = B.ops.inv x ∧ (inv x).work ≤ bound
  label_spec : ∀ i, (label i).value = B.label i ∧ (label i).work ≤ bound

namespace Meter
variable (M : Meter B)

def power : (k : ℕ) → WalkPowerLabel I k → Counted B.X
  | 0, i => M.label i
  | k+1, i => do
    let x ← power k i.1
    let y ← power k i.2
    M.mul x y

theorem power_spec (k : ℕ) (i : WalkPowerLabel I k) :
    (M.power k i).value = B.power k i ∧
    (M.power k i).work + M.bound ≤ 2^(k+1)*M.bound := by
  induction k with
  | zero =>
    have h := M.label_spec i
    rw [power,AddressLevel.power,pow_one,two_mul]
    exact ⟨h.1,Nat.add_le_add_right h.2 _⟩
  | succ k ih =>
    obtain ⟨e,h⟩ := ih i.1
    obtain ⟨f,g⟩ := ih i.2
    obtain ⟨v,w⟩ := M.mul_spec (B.power k i.1) (B.power k i.2)
    simp only [power,Counted.bind_value,Counted.bind_work,e,f,AddressLevel.power,v,true_and]
    rw [pow_succ 2 (k+1),Nat.mul_comm (2^(k+1)),Nat.mul_assoc,two_mul]
    omega

def paired (k m : ℕ) : Meter (B.paired k m) where
  bound := 2^(k+1)*M.bound
  mul := M.mul
  inv := M.inv
  label i := do
    let x ← M.power k i.2.2
    if i.1 then M.inv x else pure x
  mul_spec x y := ⟨(M.mul_spec x y).1,(M.mul_spec x y).2.trans
    (Nat.le_mul_of_pos_left _ (by positivity))⟩
  inv_spec x := ⟨(M.inv_spec x).1,(M.inv_spec x).2.trans
    (Nat.le_mul_of_pos_left _ (by positivity))⟩
  label_spec i := by
    obtain ⟨e,h⟩ := M.power_spec k i.2.2
    simp only [Counted.bind_value,Counted.bind_work,e,AddressLevel.paired]
    split
    · exact ⟨(M.inv_spec _).1,(Nat.add_le_add_left (M.inv_spec _).2 _).trans h⟩
    · exact ⟨rfl,(Nat.add_le_add_left (Nat.zero_le _) _).trans h⟩

variable {n : ℕ} (edges : Fin n ≃ I × B.X) (T : State n)

def cell (x : B.X) (i j : Fin T.size) : Counted Bit := do
  let a := edges T.free[j.val]
  let z ← M.mul x a.2
  (⟨word T.columns[i.val] (edges.symm (a.1,z)),4⟩ : Counted _)

end Meter
end QLDPCEncoding.AddressLevel
