import QLDPCEncoding.FaceStream
import QLDPCEncoding.ScheduleListing

namespace QLDPCEncoding.BitListing
variable {W : Type} {n : ℕ} (a : W → Counted (List Bool))

def writeGate (g : CNOT W) := concatWithWork (a g.control) (a g.target)

def writeSchedule (x : Records W) :=
  concatWithWork (concatWithWork (layered a x.1.1) (layered a x.1.2))
    (concatWithWork (listWithWork a x.2.1) (layered (writeGate a) x.2.2))

theorem writeSchedule_eq (addr : W ≃ Fin n) (he : ∀ i, (a i).value = (wire addr i).value)
    (x : Records W) : (writeSchedule a x).value = (serialize addr x).value := by
  simp only [writeSchedule,serialize,layered,concatWithWork_value,listWithWork_value,
    writeGate,gate,he]

theorem writeSchedule_work (c : ℕ) (hw : ∀ i, (a i).work ≤ c*((a i).value.length+1))
    (x : Records W) :
    (writeSchedule a x).work ≤ (8*c+120)*((writeSchedule a x).value.length+1) := by
  have hg (g : CNOT W) : (writeGate a g).work ≤ (2*c+8)*((writeGate a g).value.length+1) :=
    concatWithWork_work_le _ _ c (hw _) (hw _)
  have rows {U : Type} (w : U → Counted (List Bool))
      (h : ∀ i, (w i).work ≤ (2*c+8)*((w i).value.length+1)) (ls : List (List U)) :
      (layered w ls).work ≤ (2*c+24)*((layered w ls).value.length+1) := by
    have hh := listWithWork_work_le (listWithWork w) ls (2*c+8+8)
      (fun row _ => (listWithWork_work_le _ row _ (fun i _ => h i)).trans
        (Nat.mul_le_mul_left _ (Nat.le_succ _)))
    exact hh.trans (Nat.mul_le_mul_left _ (Nat.le_succ _))
  have hx := rows a (fun i => (hw i).trans (Nat.mul_le_mul_right _ (by omega)))
  have hh := listWithWork_work_le _ x.2.1 c (fun i _ => hw i)
  have hu := concatWithWork_work_le _ _ (2*c+24) (hx x.1.1) (hx x.1.2)
  have hv := concatWithWork_work_le (listWithWork a x.2.1) _ (2*c+24)
    (hh.trans (Nat.mul_le_mul (by omega) (Nat.le_succ _))) (rows _ hg x.2.2)
  exact (concatWithWork_work_le _ _ _ hu hv).trans (Nat.mul_le_mul_right _ (by omega))

theorem serialize_length_le (addr : W ≃ Fin n) (x : Records W) :
    (serialize addr x).value.length ≤ (serialize addr x).work := by
  have h (y z : Counted (List Bool)) (hy : y.value.length ≤ y.work)
      (hz : z.value.length ≤ z.work) :
      (concatWithWork y z).value.length ≤ (concatWithWork y z).work := by
    rw [concatWithWork_value,List.length_append]
    exact (Nat.add_le_add hy hz).trans (Nat.le_add_right _ _)
  exact h _ _ (h _ _ (listWithWork_length_le _ _) (listWithWork_length_le _ _))
    (h _ _ (listWithWork_length_le _ _) (listWithWork_length_le _ _))

end QLDPCEncoding.BitListing

namespace QLDPCEncoding.AddressLevel.GroupDigits
open BitListing
variable {A : Type} {a h : ℕ} {B : AddressLevel A} (G : GroupDigits B h) (labels : Fin a ≃ A)

theorem schedule_digits (x : Records (Face A A B.X)) :
    let w := Nat.clog 2 (a*(a*B.n))
    let y := writeSchedule (G.writeFace labels) x
    let z := serialize (faceOrder labels B).symm x
    y.value = z.value ∧ y.work ≤ (8*((16*h+25)*(w+1))+120)*(z.work+1) := by
  intro w y z
  have he : y.value = z.value := writeSchedule_eq _ _ (fun i => (G.writeFace_spec labels i).1) x
  refine ⟨he,(writeSchedule_work _ ((16*h+25)*(w+1)) ?_ x).trans ?_⟩
  · intro i
    rw [(G.writeFace_spec labels i).1,wire_width,mul_assoc,← pow_two]
    exact (G.writeFace_spec labels i).2
  · unfold y at he
    rw [he]
    exact Nat.mul_le_mul_left _ (Nat.add_le_add_right (serialize_length_le _ x) _)

end QLDPCEncoding.AddressLevel.GroupDigits
