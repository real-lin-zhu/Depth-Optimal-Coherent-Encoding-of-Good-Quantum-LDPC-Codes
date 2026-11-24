import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Prod
import Mathlib.Tactic.Abel

/-!
# Binary periodic maps

The inverse-addition argument in Section 3 uses Frobenius only on commuting
elements. The ambient ring may be a matrix ring or an endomorphism ring.
-/

namespace QLDPCEncoding

abbrev Bit := ZMod 2
abbrev Bits (ι : Type*) := ι → Bit

theorem bit_add_self (a : Bit) : a + a = 0 := by
  rw [← two_mul, show (2 : Bit) = 0 by decide, zero_mul]

theorem binary_add_self {A : Type*} [AddCommGroup A] [Module Bit A] (x : A) :
    x + x = 0 := by
  have h := add_smul (1 : Bit) 1 x
  rw [bit_add_self, zero_smul, one_smul] at h
  exact h.symm

theorem square_add_of_commute {R : Type*} [Semiring R]
    (h₂ : ∀ a : R, a + a = 0) {a b : R} (h : Commute a b) :
    (a + b) ^ 2 = a ^ 2 + b ^ 2 := by
  simp only [pow_two, add_mul, mul_add, ← h.eq]
  calc
    a * a + a * b + (a * b + b * b) = a * a + b * b + (a * b + a * b) := by abel
    _ = a * a + b * b := by rw [h₂, add_zero]

theorem add_pow_dyadic {R : Type*} [Semiring R]
    (h₂ : ∀ a : R, a + a = 0) {a b : R} (h : Commute a b) (j : ℕ) :
    (a + b) ^ (2 ^ j : ℕ) = a ^ (2 ^ j : ℕ) + b ^ (2 ^ j : ℕ) := by
  induction j with
  | zero => simp
  | succ j ih =>
    simp only [pow_succ (2 : ℕ), pow_mul, ih]
    exact square_add_of_commute h₂ ((h.pow_left _).pow_right _)

theorem period_of_nilpotent {A : Type*} [AddCommGroup A] [Module Bit A]
    (K : Module.End Bit A) {ell j : ℕ} (h : K ^ ell = 0) (hle : ell ≤ 2 ^ j) :
    (1 + K) ^ (2 ^ j : ℕ) = 1 := by
  rw [add_pow_dyadic binary_add_self (Commute.one_left K), one_pow,
    ← Nat.add_sub_of_le hle, pow_add, h, zero_mul, add_zero]

theorem predecessor_pow_mul {R : Type*} [Monoid R] (U : R) {T : ℕ}
    (hT : 0 < T) (h : U ^ T = 1) : U ^ (T - 1) * U = 1 := by
  rw [← pow_succ, Nat.sub_add_cancel hT, h]

theorem mul_predecessor_pow {R : Type*} [Monoid R] (U : R) {T : ℕ}
    (hT : 0 < T) (h : U ^ T = 1) : U * U ^ (T - 1) = 1 := by
  rw [← pow_succ', Nat.sub_add_cancel hT, h]

end QLDPCEncoding
