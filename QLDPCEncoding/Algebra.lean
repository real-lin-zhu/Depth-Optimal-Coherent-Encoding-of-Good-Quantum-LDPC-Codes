import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Prod
import Mathlib.Tactic.Abel

/-! Binary arithmetic and the dyadic power identity of Section 5. -/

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

end QLDPCEncoding
