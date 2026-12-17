import QLDPCEncoding.CNOTTranspose


/-! Reversibility of the emitted CNOT list. -/

namespace QLDPCEncoding

namespace CNOT

variable {W : Type*} [DecidableEq W]

@[simp] theorem apply_apply (g : CNOT W) (x : Bits W) : g.apply (g.apply x) = x := by
  funext i
  by_cases h : g.target = i
  · subst i
    simp [apply, g.distinct.symm, add_assoc, bit_add_self]
  · simp [apply, h]

theorem run_reverse_run (gates : List (CNOT W)) (x : Bits W) :
    run gates.reverse (run gates x) = x := by
  induction gates generalizing x with
  | nil => rfl
  | cons g gs ih =>
    rw [List.reverse_cons, run_append]
    change run [g] (run gs.reverse (run gs (g.apply x))) = x
    rw [ih]
    exact apply_apply g x

/-- The positive computational-basis action of a list of addressed CNOTs. -/
def runPermutation (gates : List (CNOT W)) : Equiv.Perm (Bits W) where
  toFun := run gates
  invFun := run gates.reverse
  left_inv := run_reverse_run gates
  right_inv x := by simpa only [List.reverse_reverse] using run_reverse_run gates.reverse x

end CNOT

end QLDPCEncoding
