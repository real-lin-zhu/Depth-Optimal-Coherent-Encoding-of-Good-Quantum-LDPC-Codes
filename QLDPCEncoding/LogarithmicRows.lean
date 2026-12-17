import QLDPCEncoding.MeteredStreams
import Mathlib.Algebra.Polynomial.Eval.Degree

namespace QLDPCEncoding.AddressLevel
open Polynomial
variable {A : Type} (R : Recipe A)

theorem evalPowerBound (p : Polynomial ℕ) {x y : ℕ} (h : x ≤ y) :
    p.eval x ≤ p.eval 1 * (1+y)^p.natDegree := by
  rw [eval_eq_sum_range,eval_eq_sum_range,Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i hi
  simp only [one_pow,mul_one,mul_assoc]
  apply Nat.mul_le_mul_left
  exact (Nat.pow_le_pow_left (by omega : x ≤ 1+y) i).trans
    (Nat.pow_le_pow_right (by omega) (Nat.le_of_lt_succ (Finset.mem_range.mp hi)))

/-- The bound counts the metered operations including setup and output.
Indexed access remains a primitive operation here. -/
theorem Recipe.logarithmicRows (a : ℕ) (ha : 0 < a) (height : 0 < R.height) :
    ∃ c d : ℕ, ∀ t B, R.Bounded t B →
    ∃ Z, R.build t = some Z ∧ Z.level = B ∧
    ∀ {C D : Type} {m : ℕ} (labels : Fin a ≃ A) (flip : A → A)
      (order : Fin m ≃ Bool × Face C D Z.level.X) (sides : Bool → Bool × Bool)
      (u : C → Bits A) (v : D → Bits A),
      (sides = (fun h => (h,h)) ∨ sides = (fun h => (!h,h))) →
      Z.setup + (measuredStream Z labels flip order sides u v).work ≤
        (m+1)*(c*(1+Nat.log 2 (a*(a*B.n)))^d) := by
  obtain ⟨p,hp⟩ := R.rowPolynomial a
  refine ⟨p.eval 1,p.natDegree,fun t B h => ?_⟩
  obtain ⟨Z,hZ,e,hh⟩ := hp t B h
  obtain ⟨Y,hY,_,hs,_⟩ := h
  rw [hZ] at hY
  cases hY
  refine ⟨Z,hZ,e,?_⟩
  intro C D m labels flip order sides u v hc
  apply (hh labels flip order sides u v hc).trans
  apply Nat.mul_le_mul_left
  apply evalPowerBound
  apply Nat.le_log_of_pow_le (by decide)
  exact (hs height).trans ((Nat.le_mul_of_pos_left B.n ha).trans (Nat.le_mul_of_pos_left _ ha))

end QLDPCEncoding.AddressLevel
