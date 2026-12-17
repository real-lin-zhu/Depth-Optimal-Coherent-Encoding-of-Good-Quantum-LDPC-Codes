import QLDPCEncoding.ColumnBudget
import QLDPCEncoding.MeteredAddress
import QLDPCEncoding.AddressGroup

namespace QLDPCEncoding.InverseListing

/-- Charges for translation and relative-address calculations. -/
structure Arithmetic (G : Type) [Group G] where
  limit : ℕ
  mul : G → G → Counted G
  inv : G → Counted G
  product : ∀ x y, (mul x y).value = x*y ∧ (mul x y).work ≤ limit
  inverse : ∀ x, (inv x).value = x⁻¹ ∧ (inv x).work ≤ limit

def arithmetic {A : Type} {B : AddressLevel A} (M : B.Meter) (h : B.ops.Lawful) :
    letI := B.ops.group h
    Arithmetic B.X :=
  letI := B.ops.group h
  ⟨M.bound,M.mul,M.inv,M.mul_spec,M.inv_spec⟩

variable {I G : Type} [Group G] [DecidableEq I] (a : Arithmetic G)

def offset (x y : G) := do
  let z ← a.inv x
  a.mul z y

theorem offset_spec (x y : G) :
    (offset a x y).value = x⁻¹*y ∧ (offset a x y).work ≤ 2*a.limit := by
  simp only [offset,Counted.bind_value,Counted.bind_work,(a.inverse _).1,(a.product _ _).1,two_mul]
  exact ⟨trivial,Nat.add_le_add (a.inverse x).2 (a.product _ _).2⟩

end QLDPCEncoding.InverseListing
