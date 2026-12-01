import QLDPCEncoding.Algebra
import QEC.Coding.Stabilizer.BasisAction

/-!
# The binary Fourier measurement basis

The character columns of the Boolean cube form an orthonormal basis
of Lean-QECert's physical register. Literal X check rows act on each
column by the corresponding binary pairing sign.
-/

namespace QLDPCEncoding

open QEC.Coding QEC.Coding.PauliSymplectic QEC.Semantics

noncomputable section

variable {I : Type} [Fintype I] [DecidableEq I]

theorem binaryPairing_add_left (a b c : Bits I) :
    wordPairing (a + b) c = wordPairing a c + wordPairing b c := by
  simp [wordPairing_apply, dotProduct, add_mul, Finset.sum_add_distrib]

theorem binaryPairing_add_right (a b c : Bits I) :
    wordPairing a (b + c) = wordPairing a b + wordPairing a c := by
  simp [wordPairing_apply, dotProduct, mul_add, Finset.sum_add_distrib]

private theorem binaryPairing_symm (a b : Bits I) : wordPairing a b = wordPairing b a := by
  simp only [wordPairing_apply, dotProduct_comm]

private theorem binaryPhase_conj (b : Bit) :
    (starRingEnd ℂ) (binaryPhaseScalar b) = binaryPhaseScalar b := by
  by_cases h : b = 0 <;> simp [binaryPhaseScalar, h]

private theorem sum_binaryPairing_sign (a : Bits I) :
    (∑ x : Bits I, binaryPhaseScalar (wordPairing a x)) = if a = 0 then (Fintype.card (Bits I) : ℂ) else 0 := by
  classical
  by_cases ha : a = 0
  · subst a
    simp [wordPairing_apply, dotProduct]
  rw [if_neg ha]
  have hx : ∃ i, a i ≠ 0 := by
    by_contra! h
    exact ha (funext h)
  obtain ⟨i, hi⟩ := hx
  let e : Equiv.Perm (Bits I) := Equiv.addRight (Pi.single i 1)
  have hunit : wordPairing a (Pi.single i (1 : Bit)) = 1 := by
    rw [wordPairing_apply, dotProduct_single_one]
    exact zmod_two_eq_one_of_ne_zero hi
  have hflip (x : Bits I) :
      binaryPhaseScalar (wordPairing a (e x)) = -binaryPhaseScalar (wordPairing a x) := by
    change binaryPhaseScalar (wordPairing a (x + Pi.single i 1)) = _
    rw [binaryPairing_add_right, hunit, binaryPhaseScalar_add, binaryPhaseScalar_one, mul_neg_one]
  have hsum := Equiv.sum_comp e (fun x => binaryPhaseScalar (wordPairing a x))
  simp only [Function.comp_apply, hflip, Finset.sum_neg_distrib] at hsum
  apply (mul_eq_zero.mp (show (2 : ℂ) * (∑ x : Bits I, binaryPhaseScalar (wordPairing a x)) = 0 by
    linear_combination -hsum)).resolve_left (by norm_num)

private def fourierScale (I : Type) [Fintype I] [DecidableEq I] : ℝ := (Real.sqrt (Fintype.card (Bits I) : ℝ))⁻¹

def binaryFourierKet (b : Bits I) : Qubit.QubitRegister I :=
  WithLp.toLp 2 (fun x : Bits I => (fourierScale I : ℂ) * binaryPhaseScalar (wordPairing b x))

private theorem binaryFourierKet_orthonormal : Orthonormal ℂ (binaryFourierKet (I := I)) := by
  classical
  rw [orthonormal_iff_ite]
  intro a b
  let α : ℂ := fourierScale I
  have hα : (starRingEnd ℂ) α = α := Complex.conj_ofReal _
  have hn : 0 < (Fintype.card (Bits I) : ℝ) := by exact_mod_cast Fintype.card_pos
  have hunit : α * α * (Fintype.card (Bits I) : ℂ) = 1 := by
    have hr : fourierScale I * fourierScale I * (Fintype.card (Bits I) : ℝ) = 1 := by
      unfold fourierScale
      rw [← mul_inv_rev, Real.mul_self_sqrt hn.le, inv_mul_cancel₀ hn.ne']
    change (fourierScale I : ℂ) * (fourierScale I : ℂ) * (Fintype.card (Bits I) : ℂ) = 1
    exact_mod_cast hr
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  change (∑ x : Bits I, (α * binaryPhaseScalar (wordPairing b x)) *
    (starRingEnd ℂ) (α * binaryPhaseScalar (wordPairing a x))) = _
  have hterm (x : Bits I) :
      (α * binaryPhaseScalar (wordPairing b x)) * (starRingEnd ℂ) (α * binaryPhaseScalar (wordPairing a x)) =
        (α * α) * binaryPhaseScalar (wordPairing (a + b) x) := by
    rw [map_mul, hα, binaryPhase_conj, binaryPairing_add_left, binaryPhaseScalar_add]
    ring
  simp only [hterm, ← Finset.mul_sum, sum_binaryPairing_sign]
  by_cases hab : a = b
  · subst b
    simpa only [binary_add_self, if_true, eq_self_iff_true] using hunit
  · have hzero : a + b ≠ 0 := by
      intro h
      apply hab
      have he := congrArg (fun x : Bits I => x + b) h
      simpa only [add_assoc, binary_add_self, add_zero, zero_add] using he
    simp [hzero, hab]

/-- The tensor X measurement basis, indexed in the same physical
coordinate order as the computational basis. -/
def binaryFourierBasis : OrthonormalBasis (Bits I) ℂ (Qubit.QubitRegister I) :=
  (basisOfOrthonormalOfCardEqFinrank (binaryFourierKet_orthonormal (I := I)) (by
    rw [Fintype.card_fun, ZMod.card, Qubit.finrank_qubitRegister])).toOrthonormalBasis (by
      simpa only [coe_basisOfOrthonormalOfCardEqFinrank] using binaryFourierKet_orthonormal (I := I))

theorem binaryFourierBasis_apply (b : Bits I) : binaryFourierBasis b = binaryFourierKet b := by
  simp [binaryFourierBasis]

theorem cssXCheck_apply_binaryFourierBasis (a b : Bits I) :
    toQubitOperator (cssXCheck a) (binaryFourierBasis b) =
      binaryPhaseScalar (wordPairing a b) • binaryFourierBasis b := by
  classical
  rw [binaryFourierBasis_apply]
  apply PiLp.ext
  intro x
  let y : Bits I := x
  erw [toQubitOperator_apply]
  simp only [cssXCheck, xSupport, zSupport, binaryPhaseScalar_zero, one_mul, PiLp.smul_apply]
  change Qubit.zSupportPhase (binarySupport 0) (Qubit.flipSupport (binarySupport a) y) *
      ((fourierScale I : ℂ) * binaryPhaseScalar (wordPairing b (Qubit.flipSupport (binarySupport a) y))) =
    binaryPhaseScalar (wordPairing a b) * ((fourierScale I : ℂ) * binaryPhaseScalar (wordPairing b y))
  have hzero (z : Qubit.Bitstring I) : Qubit.zSupportPhase (binarySupport (0 : Bits I)) z = 1 := by
    simp [Qubit.zSupportPhase, binarySupport]
  rw [hzero, one_mul, flipSupport_binarySupport_eq_add, binaryPairing_add_right,
    binaryPhaseScalar_add, binaryPairing_symm a b]
  ring

end

end QLDPCEncoding
