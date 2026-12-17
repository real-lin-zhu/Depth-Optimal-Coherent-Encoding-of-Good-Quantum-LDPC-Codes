import QLDPCEncoding.FaceStream

namespace QLDPCEncoding.AddressLevel.GroupDigits
open BitListing OrderedNativeChecks
variable {A C D : Type} {a h m : ℕ} {B : AddressLevel A} (G : GroupDigits B h)
    (labels : Fin a ≃ A) (order : Fin m ≃ Bool × Face C D B.X)

def expansion (h w : ℕ) := (16*h+25)*(w+1)+8+8

theorem compareRows (rs : List ((Bool × Face C D B.X) × List (Face A A B.X))) :
    let w := Nat.clog 2 (a*(a*B.n))
    let x := layered (G.writeFace labels) (rs.map Prod.snd)
    let y := writeRows (indices order (faceOrder labels B) rs)
    x.value = y.value ∧ x.work ≤ expansion h w * y.work := by
  intro w x y
  have he : x.value = y.value := by
    simp only [x,y,writeRows,indices,layered,listWithWork_value,List.map_map,
      Function.comp_def,list,List.flatMap_map,(G.writeFace_spec labels _).1]
    rfl
  have hw (p : Face A A B.X) : (G.writeFace labels p).value.length = w := by
    rw [(G.writeFace_spec labels p).1,wire_width]
  have hx : x.work ≤ expansion h w*x.value.length := by
    apply (G.layers_work labels (rs.map Prod.snd)).trans_eq
    simp only [x,layered,listWithWork_value]
    exact congrArg (expansion h w * ·) (length_lists _ w hw _).symm
  rw [he] at hx
  exact ⟨he,hx.trans (Nat.mul_le_mul_left _ (listWithWork_length_le _ _))⟩

variable (Z : Built A) (G' : GroupDigits Z.level h) (flip : A → A)
    (ord : Fin m ≃ Bool × Face C D Z.level.X)
    (sides : Bool → Bool × Bool) (u : C → Bits A) (v : D → Bits A)

def stream : Counted (List Bool) := do
  let rs ← Z.meter.emit labels flip ord sides u v
  layered (G'.writeFace labels) (rs.map Prod.snd)

theorem stream_spec :
    let x := stream labels Z G' flip ord sides u v
    let y := measuredStream Z labels flip ord sides u v
    let w := Nat.clog 2 (a*(a*Z.level.n))
    x.value = y.value ∧ x.work ≤ expansion h w*y.work := by
  intro x y w
  let rs := Z.meter.emit labels flip ord sides u v
  obtain ⟨e,c⟩ := G'.compareRows labels ord rs.value
  refine ⟨e,?_⟩
  simp only [x,y,stream,measuredStream,Counted.bind_work,Nat.mul_add]
  exact Nat.add_le_add (Nat.le_mul_of_pos_left _ (by unfold expansion; omega)) c

end QLDPCEncoding.AddressLevel.GroupDigits
