import QLDPCEncoding.AddressDigits

namespace QLDPCEncoding.BinaryAddress
open TailEvaluation BitListing

theorem wireDigits {n : ℕ} {W : Type} (e : W ≃ Fin n) (x : W) :
    (wire e x).value = digits (Nat.clog 2 n) (e x).val := by
  apply List.ext_getElem
  · rw [wire_width,digitLength]
  intro i h h'
  have hi : i < Nat.clog 2 n := by rwa [wire_width] at h
  have hv := digit_at hi (e x).val
  rw [List.getElem?_eq_getElem h',Option.some.injEq,← Nat.testBit_eq_decide_div_mod_eq] at hv
  rw [hv]
  simp only [wire,List.getElem_ofFn]
  rfl

/-- Compute a product coordinate in binary using the stride of the second axis. -/
def combine (w : ℕ) (stride first second : List Bool) : Counted (List Bool) := do
  let high ← times w stride first
  plus high second false

theorem combine_spec {n m : ℕ} (i : Fin n) (j : Fin m) (w : ℕ) (h : n*m ≤ 2^w) :
    let z := combine w (digits w m) (digits w i.val) (digits w j.val)
    z.value = digits w (finProdFinEquiv (i,j)).val ∧ z.work ≤ 10*(w+1)^2 := by
  have hi : i.val < 2^w := i.isLt.trans_le ((Nat.le_mul_of_pos_right n
    (Nat.zero_lt_of_lt j.isLt)).trans h)
  obtain ⟨a,b⟩ := times_spec w w i.val m hi
  obtain ⟨c,d⟩ := plus_spec w (i.val*m) j.val false
  simp only [combine,Counted.bind_work,Counted.bind_value,a,c,d]
  constructor
  · simp [Nat.add_comm,Nat.mul_comm]
  · nlinarith

end QLDPCEncoding.BinaryAddress
