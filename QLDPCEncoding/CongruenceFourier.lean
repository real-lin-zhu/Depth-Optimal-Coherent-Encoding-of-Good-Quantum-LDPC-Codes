import Mathlib.Analysis.Fourier.ZMod
import Mathlib.Tactic

/-!
# Fourier mass of a pair of congruence coordinates

The cyclic Fourier transform is the Mathlib transform with counting
measure. The squared norms scale by the modulus, and the transform in
two coordinates scales by its square.
-/

namespace QLDPCEncoding.CongruenceSeed

noncomputable section

variable {m : ℕ} [NeZero m]

theorem cyclicCharacter_norm (j : ZMod m) : ‖ZMod.stdAddChar j‖ = 1 := by
  rw [ZMod.stdAddChar_apply, Circle.norm_coe]

private theorem conjugate_cyclicCharacter (j : ZMod m) :
    starRingEnd ℂ (ZMod.stdAddChar j) = ZMod.stdAddChar (-j) := by
  rw [ZMod.stdAddChar_apply, ZMod.stdAddChar_apply, AddChar.map_neg_eq_inv]
  exact (Circle.coe_inv_eq_conj _).symm

private theorem conjugate_cyclic_dft (f : ZMod m → ℂ) (k : ZMod m) :
    starRingEnd ℂ (ZMod.dft f k) = ZMod.dft (fun j => starRingEnd ℂ (f j)) (-k) := by
  simp only [ZMod.dft_apply, smul_eq_mul, map_sum, map_mul, conjugate_cyclicCharacter, neg_neg, mul_neg]

private theorem cyclic_dft_pairing (f g : ZMod m → ℂ) :
    (∑ k, f k * ZMod.dft g k) = ∑ k, ZMod.dft f k * g k := by
  simp only [ZMod.dft_apply, smul_eq_mul, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  apply Finset.sum_congr rfl
  intro j _
  rw [mul_comm k j]
  ring

/-- Parseval for the unnormalized cyclic transform. -/
theorem cyclic_dft_sum_sq_norm (f : ZMod m → ℂ) :
    (∑ k, ‖ZMod.dft f k‖ ^ 2) = (m : ℝ) * ∑ k, ‖f k‖ ^ 2 := by
  have hnorm (z : ℂ) : ((‖z‖ ^ 2 : ℝ) : ℂ) = z * starRingEnd ℂ z := by
    rw [Complex.sq_norm]
    exact (Complex.mul_conj z).symm
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_natCast, hnorm]
  calc
    _ = ∑ k, ZMod.dft f k * ZMod.dft (fun j => starRingEnd ℂ (f (-j))) k := by
      simp only [conjugate_cyclic_dft]
      have hneg := ZMod.dft_comp_neg (fun j : ZMod m => starRingEnd ℂ (f j))
      exact Finset.sum_congr rfl (fun k _ => congrArg (ZMod.dft f k * ·) (congrFun hneg k).symm)
    _ = ∑ k, ZMod.dft (ZMod.dft f) k * starRingEnd ℂ (f (-k)) := cyclic_dft_pairing _ _
    _ = (m : ℂ) * ∑ k, f (-k) * starRingEnd ℂ (f (-k)) := by
      simp only [ZMod.dft_dft, smul_eq_mul, mul_assoc, ← Finset.mul_sum]
    _ = _ := congrArg ((m : ℂ) * ·) (Equiv.sum_comp (Equiv.neg _) (fun k => f k * starRingEnd ℂ (f k)))

/-- The counting-measure transform in the two cyclic directions. -/
def cyclicPairDFT (f : ZMod m × ZMod m → ℂ) (k : ZMod m × ZMod m) : ℂ :=
  ZMod.dft (fun x => ZMod.dft (fun y => f (x, y)) k.2) k.1

/-- The pair transform is the sum against the character of the two
coordinates, with the negative sign of the Fourier convention. -/
theorem cyclicPairDFT_apply (f : ZMod m × ZMod m → ℂ) (k : ZMod m × ZMod m) :
    cyclicPairDFT f k = ∑ j : ZMod m × ZMod m,
      ZMod.stdAddChar (-(j.1 * k.1 + j.2 * k.2)) * f j := by
  simp only [cyclicPairDFT, ZMod.dft_apply, smul_eq_mul, Fintype.sum_prod_type, Finset.mul_sum, neg_add,
    AddChar.map_add_eq_mul, mul_assoc]

/-- Parseval for the two-dimensional transform. -/
theorem cyclicPairDFT_sum_sq_norm (f : ZMod m × ZMod m → ℂ) :
    (∑ k, ‖cyclicPairDFT f k‖ ^ 2) = (m : ℝ) ^ 2 * ∑ k, ‖f k‖ ^ 2 := by
  simp only [Fintype.sum_prod_type, cyclicPairDFT]
  rw [Finset.sum_comm]
  simp only [cyclic_dft_sum_sq_norm]
  rw [← Finset.mul_sum, Finset.sum_comm]
  simp only [cyclic_dft_sum_sq_norm, ← Finset.mul_sum, ← mul_assoc, ← pow_two]

end

end QLDPCEncoding.CongruenceSeed
