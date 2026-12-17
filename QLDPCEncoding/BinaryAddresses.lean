import QLDPCEncoding.SplitAddresses
import QLDPCEncoding.AddressExtension

namespace QLDPCEncoding.AddressOps.Edge
open CayleyEdgeCoordinates BinaryKernelElimination TailProjection

abbrev Binary (m : ℕ) := Multiplicative (Bits (Fin m))

def maskOrder (m : ℕ) : Finset (Fin m) ≃ Binary m :=
  indicators.trans Multiplicative.ofAdd

theorem maskProduct (m : ℕ) (s : Finset (Fin m)) :
    maskOrder m s = ∏ i ∈ s, Multiplicative.ofAdd (Pi.single i (1 : Bit)) := by
  have he : indicators s = ∑ i ∈ s, (Pi.single i 1 : Bits (Fin m)) := by
    funext i
    simp [indicators,Finset.sum_apply,Pi.single_apply]
  change Multiplicative.ofAdd (indicators s) = _
  rw [he]
  simp

theorem binarySquare {m : ℕ} (x : Binary m) : x ^ 2 = 1 := by
  rw [pow_two]
  change x.toAdd + x.toAdd = (0 : Bits (Fin m))
  funext i
  exact (show ∀ b : Bit, b + b = 0 by decide) _

variable {X G H A : Type} [Group G] [Group H] {n : ℕ} (o : AddressOps X)
  (edges : Fin n ≃ A × X) (T : State n)

def binaryOps : AddressOps (Binary T.size × X) := liftOps o edges T

theorem binarySplit {e : X ≃ H} (ho : o.Models e) (d : Pair T X ≃ G)
    (hd : (liftOps o edges T).Models d) :
    (binaryOps o edges T).Split o.unit d e := by
  refine ⟨hd,ho.unit,fun x y => ho.mul _ _,?_⟩
  intro u v
  have h : (liftOps o edges T).mul (liftOps o edges T).unit (v.toAdd,o.unit) =
      (v.toAdd,o.unit) := by
    apply d.injective
    rw [hd.mul,hd.unit,one_mul]
  have hv := congrArg Prod.fst h
  dsimp only [liftOps] at hv
  rw [multiplyAdd_value,zero_add] at hv
  change d (u.toAdd + v.toAdd,o.unit) = d (u.toAdd,o.unit) * d (v.toAdd,o.unit)
  rw [← hd.mul]
  apply congrArg d
  apply Prod.ext
  · dsimp only [liftOps]
    rw [multiplyAdd_value,hv]
  · exact (congrArg Prod.snd h).symm

end QLDPCEncoding.AddressOps.Edge
