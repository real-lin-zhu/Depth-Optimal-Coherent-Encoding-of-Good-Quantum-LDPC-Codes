import QLDPCEncoding.AddressWidth
import QLDPCEncoding.NumberedRows

namespace QLDPCEncoding.AddressLevel.Meter
open OrderedNativeChecks NativeCheckEmission OrderedTranslationTerms
variable {A C D : Type} {a m : ℕ} {B : AddressLevel A}
    (M : Meter B) (labels : Fin a ≃ A) (flip : A → A)

def corner (l r : Bool) (p : Face A A B.X) : Counted (Face A A B.X) := do
  let x ← if l then do
      let z ← M.label p.1
      M.mul z p.2.2
    else pure p.2.2
  let y ← if r then do
      let z ← M.label p.2.1
      M.mul x z
    else pure x
  return (if l then flip p.1 else p.1,if r then flip p.2.1 else p.2.1,y)

theorem corner_spec (l r : Bool) (p : Face A A B.X) :
    (M.corner flip l r p).value =
      cornerAddress B.ops.mul B.label B.label flip flip l r p ∧
    (M.corner flip l r p).work ≤ 4*M.bound := by
  cases l <;> cases r <;>
    simp only [corner,cornerAddress,Bool.false_eq_true,if_false,if_true,Counted.bind_value,
      Counted.pure_value,Counted.bind_work,Counted.pure_work,(M.label_spec _).1,
      (M.mul_spec _ _).1,true_and,add_zero,zero_add]
  · exact Nat.zero_le _
  · have h := (M.label_spec p.2.1).2
    have g := (M.mul_spec p.2.2 (B.label p.2.1)).2
    omega
  · have h := (M.label_spec p.1).2
    have g := (M.mul_spec (B.label p.1) p.2.2).2
    omega
  · have h := (M.label_spec p.1).2
    have h' := (M.label_spec p.2.1).2
    have g := (M.mul_spec (B.label p.1) p.2.2).2
    have g' := (M.mul_spec (B.ops.mul (B.label p.1) p.2.2) (B.label p.2.1)).2
    omega

variable (order : Fin m ≃ Bool × Face C D B.X)
    (sides : Bool → Bool × Bool) (u : C → Bits A) (v : D → Bits A)

def row (i : Bool × Face C D B.X) :=
  let left := (enumerate labels).filter fun x => decide (u i.2.1 x ≠ 0)
  let right := (enumerate labels).filter fun y => decide (v i.2.2.1 y ≠ 0)
  let z := Counted.scan (left ×ˢ right) fun t =>
    M.corner flip (sides i.1).1 (sides i.1).2 (t.1,t.2,i.2.2.2)
  (⟨(i,z.value),2*a+2+z.work+z.value.length*4⟩ : Counted _)

def emit := Counted.scan (enumerate order) (M.row labels flip sides u v)

theorem emit_value :
    (M.emit labels flip order sides u v).value =
    emitRows B.ops.mul B.label B.label flip flip labels labels order sides u v := by
  simp only [emit,Counted.scan_value,row,(M.corner_spec _ _ _ _).1]
  rfl

def perRow (a b : ℕ) := 2*a+2+a^2*(4*b)+a^2*4

theorem emit_work :
    (M.emit labels flip order sides u v).work ≤ m*perRow a M.bound := by
  apply (Counted.scan_work_le _ _ (perRow a M.bound) ?_).trans_eq (by simp [enumerate])
  intro i _
  let l := (enumerate labels).filter fun x => decide (u i.2.1 x ≠ 0)
  let r := (enumerate labels).filter fun y => decide (v i.2.2.1 y ≠ 0)
  have h : (l ×ˢ r).length ≤ a^2 := by
    rw [List.length_product,pow_two]
    exact Nat.mul_le_mul ((List.length_filter_le _ _).trans_eq (by simp [enumerate]))
      ((List.length_filter_le _ _).trans_eq (by simp [enumerate]))
  unfold row perRow
  dsimp only
  rw [Counted.scan_value,List.length_map]
  refine Nat.add_le_add (Nat.add_le_add_left ?_ _) (Nat.mul_le_mul_right 4 h)
  apply (Counted.scan_work_le _ _ (4*M.bound) ?_).trans (Nat.mul_le_mul_right _ h)
  intro t _
  exact (M.corner_spec _ _ _ _).2

end QLDPCEncoding.AddressLevel.Meter
