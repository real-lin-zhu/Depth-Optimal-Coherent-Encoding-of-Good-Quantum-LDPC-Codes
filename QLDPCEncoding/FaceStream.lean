import QLDPCEncoding.FaceAddress
import QLDPCEncoding.DigitProgram
import QLDPCEncoding.MeteredStreams

namespace QLDPCEncoding.AddressLevel.GroupDigits
open BinaryAddress BitListing TailEvaluation OrderedNativeChecks
variable {A : Type} {a h : ℕ} {B : AddressLevel A} (G : GroupDigits B h) (labels : Fin a ≃ A)

def writeFace (p : Face A A B.X) : Counted (List Bool) := do
  let w := Nat.clog 2 (a*(a*B.n))
  let g ← G.read w p.2.2
  let fields ← (⟨(digits w B.n,digits w (a*B.n),
    digits w (labels.symm p.1).val,digits w (labels.symm p.2.1).val),4*w⟩ : Counted _)
  face w fields.1 fields.2.1 fields.2.2.1 fields.2.2.2 g

theorem writeFace_spec (p : Face A A B.X) :
    let w := Nat.clog 2 (a*(a*B.n))
    (G.writeFace labels p).value = (wire (faceOrder labels B).symm p).value ∧
    (G.writeFace labels p).work ≤ (16*h+25)*(w+1)^2 := by
  intro w
  have ha := Nat.zero_lt_of_lt (labels.symm p.1).isLt
  have hn : B.n ≤ 2^w := ((Nat.le_mul_of_pos_left B.n ha).trans
    (Nat.le_mul_of_pos_left _ ha)).trans (Nat.le_pow_clog (by decide) _)
  obtain ⟨e,c⟩ := G.spec w hn p.2.2
  obtain ⟨d,t⟩ := face_spec labels B p
  unfold writeFace
  simp only [Counted.bind_value,Counted.bind_work]
  rw [e]
  refine ⟨d,(Nat.add_le_add c (Nat.add_le_add_left t _)).trans ?_⟩
  unfold digitBudget w
  nlinarith

theorem layers_work (ls : List (List (Face A A B.X))) :
    let w := Nat.clog 2 (a*(a*B.n))
    (layered (G.writeFace labels) ls).work ≤ ((16*h+25)*(w+1)+8+8)*
      (1+2*ls.length+ls.flatten.length*(1+w)) := by
  intro w
  have len (x : Face A A B.X) : (G.writeFace labels x).value.length = w := by
    rw [(G.writeFace_spec labels x).1,wire_width]
  apply layered_work _ _ _ len
  intro x
  rw [len, mul_assoc,← pow_two]
  exact (G.writeFace_spec labels x).2

end QLDPCEncoding.AddressLevel.GroupDigits
