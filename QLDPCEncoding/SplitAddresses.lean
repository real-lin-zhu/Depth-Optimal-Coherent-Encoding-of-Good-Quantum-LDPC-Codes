import QLDPCEncoding.AddressBlocks
import QLDPCEncoding.AddressOps
import QLDPCEncoding.TailProjection

namespace QLDPCEncoding.AddressOps
open AddressBlocks
variable {X H G K I : Type} [Group H] [Group G] [Group K]
  (o : AddressOps (K × X)) (z : X)

def rightPair (p : X × K) := o.mul (1,p.1) (p.2,z)
def splitPair (y : K × X) := (y.2,(o.mul (o.inv (1,y.2)) y).1)

structure Split (d : K × X ≃ G) (e : X ≃ H) : Prop where
  model : o.Models d
  zero : e z = 1
  proj : ∀ x y, e (o.mul x y).2 = e x.2 * e y.2
  kernel : ∀ u v : K, d (u*v,z) = d (u,z) * d (v,z)

variable {d : K × X ≃ G} {e : X ≃ H} (s : o.Split z d e)
include s in
theorem pair_left : Function.LeftInverse (o.splitPair) (o.rightPair z) := by
  rintro ⟨x,u⟩
  have hx : (o.rightPair z (x,u)).2 = x := by
    apply e.injective
    simp [rightPair,s.proj,s.zero]
  have hy : o.mul (o.inv (1,x)) (o.rightPair z (x,u)) = (u,z) := by
    apply d.injective
    simp [rightPair,s.model.mul,s.model.inv]
  simp only [splitPair,hx,hy]

include s in
theorem pair_right : Function.RightInverse (o.splitPair) (o.rightPair z) := by
  intro y
  let a := ((1 : K),y.2)
  let b := o.mul (o.inv a) y
  have hb : o.mul a b = y := by
    apply d.injective
    simp [b,s.model.mul,s.model.inv]
  have hz : b.2 = z := by
    apply e.injective
    have h := s.proj a b
    rw [hb] at h
    rw [s.zero]
    exact mul_left_cancel (a := e y.2) (h.symm.trans (mul_one _).symm)
  change o.mul a (b.1,z) = y
  rw [← hz]
  exact hb

def rightOrder (hl : Function.LeftInverse (o.splitPair) (o.rightPair z))
    (hr : Function.RightInverse (o.splitPair) (o.rightPair z)) : X × K ≃ K × X :=
  ⟨o.rightPair z,o.splitPair,hl,hr⟩

def physicalOrder (I : Type) (r : X × K ≃ G) : (I × X) × K ≃ I × G :=
  (Equiv.prodAssoc _ _ _).trans ((Equiv.refl I).prodCongr r)

include s in
theorem rightCoordinates (I : Type) [Fintype I] [DecidableEq I] [Fintype G] [Fintype X]
    [DecidableEq X] [Fintype K] :
    RightCoordinates (physicalOrder I ((o.rightOrder z (o.pair_left z s) (o.pair_right z s)).trans d)) := by
  have hi (v : K) : d (v⁻¹,z) = (d (v,z))⁻¹ := by
    have h : d (1,z) = 1 := by simpa using (s.kernel 1 1).symm
    apply eq_inv_of_mul_eq_one_left
    rw [← s.kernel,inv_mul_cancel,h]
  refine ⟨fun _ _ => rfl,?_⟩
  rintro ⟨i,x⟩ ⟨j,y⟩ u v
  change d (o.mul (1,x) (u,z)) * (d (o.mul (1,y) (v,z)))⁻¹ =
    d (o.mul (1,x) (u*v⁻¹,z)) * (d (o.mul (1,y) (1,z)))⁻¹
  have h : d (1,z) = 1 := by simpa using (s.kernel 1 1).symm
  simp only [s.model.mul,s.kernel,hi,h,mul_one,mul_inv_rev,mul_assoc]

end QLDPCEncoding.AddressOps
