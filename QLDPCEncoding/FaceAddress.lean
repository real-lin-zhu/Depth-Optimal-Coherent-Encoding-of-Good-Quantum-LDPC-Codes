import QLDPCEncoding.ProductAddress
import QLDPCEncoding.AddressChecks

namespace QLDPCEncoding.BinaryAddress
open AddressLevel BitListing TailEvaluation

def face (w : ℕ) (inner outer i j g : List Bool) : Counted (List Bool) := do
  let x ← combine w inner j g
  combine w outer i x

theorem face_spec {A : Type} {a : ℕ} (labels : Fin a ≃ A) (B : AddressLevel A)
    (p : Face A A B.X) :
    let w := Nat.clog 2 (a*(a*B.n))
    let z := face w (digits w B.n) (digits w (a*B.n))
      (digits w (labels.symm p.1).val) (digits w (labels.symm p.2.1).val)
      (digits w (B.order.symm p.2.2).val)
    z.value = (wire (faceOrder labels B).symm p).value ∧ z.work ≤ 20*(w+1)^2 := by
  intro w z
  have h : a*(a*B.n) ≤ 2^w := Nat.le_pow_clog (by decide) _
  let i := labels.symm p.1
  let j := labels.symm p.2.1
  let g := B.order.symm p.2.2
  have ha := Nat.zero_lt_of_lt i.isLt
  obtain ⟨u,v⟩ := combine_spec j g w ((Nat.le_mul_of_pos_left _ ha).trans h)
  obtain ⟨x,y⟩ := combine_spec i (finProdFinEquiv (j,g)) w h
  unfold z face
  rw [Counted.bind_value,Counted.bind_work,u,x,wireDigits]
  exact ⟨rfl,(Nat.add_le_add v y).trans (by omega)⟩

end QLDPCEncoding.BinaryAddress
