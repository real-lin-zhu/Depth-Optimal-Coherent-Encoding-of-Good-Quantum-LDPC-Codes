import QLDPCEncoding.BinaryAddresses

namespace QLDPCEncoding.AddressOps
variable {X H : Type} (o : AddressOps X)

/-- Correctness is erased. Only the address operations determine the group
arithmetic used by the sparse scans and matching generator. -/
def Lawful : Prop := ∃ (D : Type) (_ : Group D) (e : X ≃ D), o.Models e

@[instance_reducible] def group (h : o.Lawful) : Group X where
  one := o.unit
  mul := o.mul
  inv := o.inv
  mul_assoc := by
    obtain ⟨D,g,e,m⟩ := h
    intro x y z
    apply e.injective
    change e (o.mul (o.mul x y) z) = e (o.mul x (o.mul y z))
    simp only [m.mul,mul_assoc]
  one_mul := by
    obtain ⟨D,g,e,m⟩ := h
    intro x
    apply e.injective
    change e (o.mul o.unit x) = _
    rw [m.mul,m.unit,one_mul]
  mul_one := by
    obtain ⟨D,g,e,m⟩ := h
    intro x
    apply e.injective
    change e (o.mul x o.unit) = _
    rw [m.mul,m.unit,mul_one]
  inv_mul_cancel := by
    obtain ⟨D,g,e,m⟩ := h
    intro x
    apply e.injective
    change e (o.mul (o.inv x) x) = e o.unit
    rw [m.mul,m.inv,m.unit,inv_mul_cancel]

theorem self (h : o.Lawful) :
    letI := o.group h
    o.Models (Equiv.refl X) := by
  let _ := o.group h
  exact ⟨rfl,fun _ _ => rfl,fun _ => rfl⟩

def decode [Group H] (e : X ≃ H) (h : o.Models e) :
    letI := o.group ⟨H,inferInstance,e,h⟩
    X ≃* H :=
  letI := o.group ⟨H,inferInstance,e,h⟩
  { e with map_mul' := h.mul }

namespace Edge
open BinaryKernelElimination AddressBlocks
variable {A : Type} {n : ℕ} (edges : Fin n ≃ A × X) (T : State n)
  (h : o.Lawful) (b : (binaryOps o edges T).Lawful)

include h b in
theorem splitSelf :
    letI := o.group h
    letI := (binaryOps o edges T).group b
    (binaryOps o edges T).Split o.unit (Equiv.refl _) (Equiv.refl _) := by
  let _ := o.group h
  let _ := (binaryOps o edges T).group b
  exact binarySplit (G := Binary T.size × X) o edges T (o.self h) (Equiv.refl _) ((binaryOps o edges T).self b)

include h b in
def layout (I : Type) : (I × X) × Binary T.size ≃ I × (Binary T.size × X) :=
  letI := o.group h
  letI := (binaryOps o edges T).group b
  let a := binaryOps o edges T
  let s := splitSelf o edges T h b
  physicalOrder I (a.rightOrder o.unit (a.pair_left o.unit s) (a.pair_right o.unit s))

include h b in
theorem layout_spec (I : Type) [Fintype I] [DecidableEq I] [Fintype X] [DecidableEq X] :
    letI := (binaryOps o edges T).group b
    RightCoordinates (layout o edges T h b I) := by
  let _ := o.group h
  let _ := (binaryOps o edges T).group b
  exact rightCoordinates _ _ (splitSelf o edges T h b) I

end Edge
end QLDPCEncoding.AddressOps
