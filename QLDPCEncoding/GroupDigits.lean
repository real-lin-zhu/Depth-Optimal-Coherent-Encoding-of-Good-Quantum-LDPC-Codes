import QLDPCEncoding.AddressProgram
import QLDPCEncoding.CoordinateDigits

namespace QLDPCEncoding.AddressLevel
open BinaryAddress TailEvaluation AddressOps.Edge ExpandingTowerLevel

def digitBudget (h w : ℕ) := (16*h+1)*(w+1)^2

structure GroupDigits {I : Type} (B : AddressLevel I) (h : ℕ) where
  read : ℕ → B.X → Counted (List Bool)
  spec : ∀ w, B.n ≤ 2^w → ∀ x,
    (read w x).value = digits w (B.order.symm x).val ∧
    (read w x).work ≤ digitBudget h w

namespace GroupDigits
variable {I C : Type} {B : AddressLevel I} {h a c : ℕ}
attribute [local instance] AddressLevel.eqX

def paired (G : GroupDigits B h) (k m : ℕ) : GroupDigits (B.paired k m) h :=
  ⟨G.read,G.spec⟩

def extend (G : GroupDigits B h) (u : Fin a ≃ I) (v : Fin c ≃ C)
    (P : Matrix C I Bit) : GroupDigits (B.extend u v P) (h+1) where
  read w p := do
    let high ← coefficients w p.1
    let low ← G.read w p.2
    let stride ← (⟨digits w B.n,w⟩ : Counted _)
    combine w stride high low
  spec w hw p := by
    let T := basis B.ops (B.edgeIndices u) (B.checkIndices v) B.label P
    change 2^T.size*B.n ≤ 2^w at hw
    have hn := (Nat.le_mul_of_pos_left B.n (Nat.one_le_two_pow (n := T.size))).trans hw
    obtain ⟨e,b⟩ := G.spec w hn p.2
    obtain ⟨z,d⟩ := combine_spec (finFunctionFinEquiv p.1) (B.order.symm p.2) w hw
    simp only [Counted.bind_value,Counted.bind_work,e]
    rw [coefficients_spec w p.1]
    refine ⟨z,?_⟩
    have hc : (coefficients w p.1).work = 3*w+1 := rfl
    rw [hc]
    refine (Nat.add_le_add_left (Nat.add_le_add b (Nat.add_le_add_left d w)) _).trans ?_
    unfold digitBudget
    nlinarith

end GroupDigits
end QLDPCEncoding.AddressLevel
