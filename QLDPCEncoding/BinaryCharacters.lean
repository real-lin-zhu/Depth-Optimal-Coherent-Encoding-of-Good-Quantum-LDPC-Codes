import QLDPCEncoding.Algebra
import QLDPCEncoding.WalkMixing
import Mathlib.Algebra.Group.AddChar
import Mathlib.FieldTheory.Finiteness
import Mathlib.LinearAlgebra.Dual.Lemmas
import QEC.Coding.Core.Definitions

/-!
# Real characters of a binary dual space

The codeword labels the character and each evaluation gives a sign.
The Rayleigh bound for the evaluation walk follows from its eigenvalue
on each nonconstant character.
-/

namespace QLDPCEncoding

open QEC.Coding

noncomputable section

def bitSign : AddChar Bit ℝ where
  toFun x := if x = 0 then 1 else -1
  map_zero_eq_one' := by simp
  map_add_eq_mul' x y := by
    have h : ∀ a : Bit, a = 0 ∨ a = 1 := by decide
    rcases h x with rfl | rfl <;> rcases h y with rfl | rfl <;> simp [bit_add_self]

private theorem bitSign_injective : Function.Injective bitSign := by
  intro x y hxy
  have h : ∀ a : Bit, a = 0 ∨ a = 1 := by decide
  rcases h x with rfl | rfl <;> rcases h y with rfl | rfl <;> norm_num [bitSign] at *

variable {V : Type*} [AddCommGroup V] [Module Bit V]

private theorem binary_add_eq_zero_iff {x y : V} : x + y = 0 ↔ x = y := by
  constructor
  · intro h
    simpa only [add_assoc, binary_add_self, add_zero, zero_add] using congrArg (· + y) h
  · rintro rfl
    exact binary_add_self _

def binaryCharacter (v : V) : AddChar (Module.Dual Bit V) ℝ :=
  bitSign.compAddMonoidHom ((Module.Dual.eval Bit V v).toAddMonoidHom)

@[simp] theorem binaryCharacter_zero (e : Module.Dual Bit V) : binaryCharacter (0 : V) e = 1 := by
  change bitSign (e 0) = 1
  rw [map_zero, AddChar.map_zero_eq_one]

private theorem binaryCharacter_sum_over_labels [Fintype V] (a b : Module.Dual Bit V) :
    ∑ v, binaryCharacter v a * binaryCharacter v b = if a = b then (Fintype.card V : ℝ) else 0 := by
  classical
  let ψ := bitSign.compAddMonoidHom ((a + b).toAddMonoidHom)
  have hψ : ψ = 0 ↔ a + b = 0 := by
    constructor
    · intro h
      apply LinearMap.ext
      intro v
      apply bitSign_injective
      have hv := DFunLike.congr_fun h v
      change bitSign ((a + b) v) = 1 at hv
      rw [LinearMap.zero_apply, AddChar.map_zero_eq_one]
      exact hv
    · intro h
      ext v
      change bitSign ((a + b) v) = 1
      rw [h, LinearMap.zero_apply, AddChar.map_zero_eq_one]
  calc
    _ = ∑ v, ψ v := by
      apply Finset.sum_congr rfl
      intro v _
      change bitSign (a v) * bitSign (b v) = bitSign (a v + b v)
      rw [AddChar.map_add_eq_mul]
    _ = _ := by
      rw [AddChar.sum_eq_ite]
      simp only [hψ, binary_add_eq_zero_iff]

variable [Fintype V] [Fintype (Module.Dual Bit V)]

private def binaryCharacterCoefficient (f : Module.Dual Bit V → ℝ) (v : V) : ℝ :=
  (∑ e, f e * binaryCharacter v e) / Fintype.card (Module.Dual Bit V)

private theorem binaryCharacter_inversion (f : Module.Dual Bit V → ℝ) (e : Module.Dual Bit V) :
    ∑ v, binaryCharacterCoefficient f v * binaryCharacter v e = f e := by
  classical
  have hc : Fintype.card V = Fintype.card (Module.Dual Bit V) := by
    rw [Module.card_eq_pow_finrank (K := Bit) (V := V), Module.card_eq_pow_finrank (K := Bit) (V := Module.Dual Bit V),
      Subspace.dual_finrank_eq]
  have hne : (Fintype.card (Module.Dual Bit V) : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have h (a : Module.Dual Bit V) : ∑ v, (f a * binaryCharacter v a) * binaryCharacter v e =
      f a * if a = e then (Fintype.card V : ℝ) else 0 := by
    rw [← binaryCharacter_sum_over_labels, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro v _
    ring
  simp_rw [binaryCharacterCoefficient, div_mul_eq_mul_div, Finset.sum_mul, ← Finset.sum_div]
  rw [Finset.sum_comm]
  simp_rw [h]
  rw [Finset.sum_eq_single e]
  · rw [if_pos rfl, hc, mul_div_cancel_right₀ _ hne]
  · intro a _ ha
    simp [ha]
  · simp

variable {J : Type*} [Fintype J] [Nonempty J]

omit [Nonempty J] in
private theorem sum_bitSign (w : Bits J) : ∑ j, bitSign (w j) = Fintype.card J - 2 * (HammingWeight w : ℝ) := by
  calc
    _ = ∑ j, (1 - 2 * ((if w j ≠ 0 then 1 else 0 : ℕ) : ℝ)) := by
      apply Finset.sum_congr rfl
      intro j _
      by_cases h : w j = 0 <;> norm_num [bitSign, h]
    _ = _ := by
      simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
        ← Finset.mul_sum, ← Nat.cast_sum, HammingWeight, hammingSupport, Finset.card_filter]

omit [Fintype V] [Fintype (Module.Dual Bit V)] in
private theorem binaryCharacter_evaluationWalk (toggle : J → Module.Dual Bit V) (v : V) (e : Module.Dual Bit V) :
    walkAverage (fun j => Equiv.addRight (toggle j)) (binaryCharacter v) e =
      (1 - 2 * HammingWeight (fun j => toggle j v) / (Fintype.card J : ℝ)) * binaryCharacter v e := by
  have hJ : (Fintype.card J : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  change (∑ j, binaryCharacter v (e + toggle j)) / Fintype.card J = _
  simp only [AddChar.map_add_eq_mul, ← Finset.mul_sum]
  change (binaryCharacter v e * ∑ j, bitSign (toggle j v)) / Fintype.card J = _
  rw [sum_bitSign, mul_div_assoc, sub_div, div_self hJ, mul_comm]

/-- An evaluation walk has a gap from its constant eigenvalue whenever
each nonzero word sees a positive fraction of the evaluations. -/
theorem binaryEvaluationWalk_rayleigh_le (toggle : J → Module.Dual Bit V) (δ : ℝ)
    (hd : ∀ v : V, v ≠ 0 → δ * Fintype.card J ≤ (HammingWeight (fun j => toggle j v) : ℝ))
    (f : Module.Dual Bit V → ℝ) (hf : ∑ e, f e = 0) :
    ∑ e, f e * walkAverage (fun j => Equiv.addRight (toggle j)) f e ≤ (1 - 2 * δ) * sumSquares f := by
  let E := Module.Dual Bit V
  let c := binaryCharacterCoefficient f
  let eig (v : V) := 1 - 2 * (HammingWeight (fun j => toggle j v) : ℝ) / (Fintype.card J : ℝ)
  have hE : 0 < (Fintype.card E : ℝ) := by exact_mod_cast Fintype.card_pos
  have hJ : 0 < (Fintype.card J : ℝ) := by exact_mod_cast Fintype.card_pos
  have hcoeff (b : V → ℝ) : ∑ e, f e * (∑ v, b v * binaryCharacter v e) =
      Fintype.card E * ∑ v, b v * c v := by
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro v _
    calc
      _ = b v * ∑ e, f e * binaryCharacter v e := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro e _
        ring
      _ = _ := by dsimp only [c, binaryCharacterCoefficient]; field_simp; ring
  have hmass : sumSquares f = Fintype.card E * ∑ v, c v ^ 2 := by
    simpa only [c, binaryCharacter_inversion, ← pow_two, sumSquares] using hcoeff c
  have hwalk (e : E) : walkAverage (fun j => Equiv.addRight (toggle j)) f e =
      ∑ v, (c v * eig v) * binaryCharacter v e := by
    calc
      _ = walkAverage (fun j => Equiv.addRight (toggle j)) (fun e => ∑ v, c v * binaryCharacter v e) e :=
        congrArg (fun u => walkAverage (fun j => Equiv.addRight (toggle j)) u e)
          (funext fun a => (binaryCharacter_inversion f a).symm)
      _ = ∑ v, c v * walkAverage (fun j => Equiv.addRight (toggle j)) (binaryCharacter v) e := by
        simp only [walkAverage]
        rw [Finset.sum_comm, Finset.sum_div]
        simp only [← Finset.mul_sum, mul_div_assoc]
      _ = _ := by simp only [binaryCharacter_evaluationWalk, eig, mul_assoc]
  have hzero : c 0 = 0 := by simp [c, binaryCharacterCoefficient, hf]
  simp_rw [hwalk]
  rw [hcoeff, hmass, mul_left_comm (1 - 2 * δ)]
  apply mul_le_mul_of_nonneg_left _ hE.le
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro v _
  by_cases h : v = 0
  · simp [h, hzero]
  · have hl : eig v ≤ 1 - 2 * δ := by
      have hw := (le_div_iff₀ hJ).mpr (hd v h)
      dsimp only [eig]
      rw [mul_div_assoc]
      linarith only [hw]
    calc
      _ = c v ^ 2 * eig v := by ring
      _ ≤ c v ^ 2 * (1 - 2 * δ) := mul_le_mul_of_nonneg_left hl (sq_nonneg _)
      _ = _ := mul_comm _ _

end

end QLDPCEncoding
