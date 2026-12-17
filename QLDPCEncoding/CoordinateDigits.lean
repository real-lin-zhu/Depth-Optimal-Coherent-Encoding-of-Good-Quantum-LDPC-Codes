import QLDPCEncoding.ProductAddress

namespace QLDPCEncoding.BinaryAddress
open TailEvaluation
variable {d : ℕ}

/-- Read the coefficient vector in increasing order and extend it by zero. -/
def coefficients (w : ℕ) (x : Fin d → Fin 2) : Counted (List Bool) :=
  ⟨(List.range w).map (fun i => if h : i < d then decide (x ⟨i,h⟩ = 1) else false),
    3*w+1⟩

theorem coefficients_spec (w : ℕ) (x : Fin d → Fin 2) :
    (coefficients w x).value = digits w (finFunctionFinEquiv x).val := by
  let y : Fin (2^d) := finFunctionFinEquiv x
  apply List.ext_getElem
  · simp [coefficients,digitLength]
  intro i h h'
  have hi : i < w := by simpa [coefficients] using h
  have hbit := digit_at hi y.val
  rw [List.getElem?_eq_getElem h',Option.some.injEq] at hbit
  rw [hbit]
  simp only [coefficients,List.getElem_map,List.getElem_range]
  split
  · rename_i hid
    have hx : x ⟨i,hid⟩ = finFunctionFinEquiv.symm y ⟨i,hid⟩ := by simp [y]
    rw [hx]
    simp only [Fin.ext_iff]
    rfl
  · rename_i hid
    have hy := y.isLt.trans_le (Nat.pow_le_pow_right (by decide) (le_of_not_gt hid))
    simp [Nat.div_eq_of_lt hy]

end QLDPCEncoding.BinaryAddress
