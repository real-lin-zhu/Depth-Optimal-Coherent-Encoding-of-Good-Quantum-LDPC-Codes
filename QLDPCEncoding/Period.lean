import QLDPCEncoding.Algebra
import Mathlib.Algebra.CharP.Algebra
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Algebra.Polynomial.Expand
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff

/-!
# The elementary-abelian period bound

The matrix argument is stated for a commutative coefficient ring with an
augmentation whose kernel consists of square-zero elements. For an
elementary abelian subgroup, the regular representation over its algebra
has matrix size equal to the pivot width times the subgroup index.
-/

namespace QLDPCEncoding

open Polynomial

section CayleyHamilton

variable {R S ι : Type*} [CommRing R] [CharP R 2] [CommRing S] [IsDomain S]
  [Fintype ι] [DecidableEq ι]

/-- Nilpotence after reduction forces the non-leading characteristic
coefficients into the augmentation kernel. Squaring Cayley–Hamilton then
kills the residual at twice the matrix size. -/
theorem matrix_nilpotent_of_reduction
    (f : R →+* S) (hsq : ∀ a : R, f a = 0 → a ^ 2 = 0)
    (K : Matrix ι ι R) (hred : IsNilpotent (K.map f)) :
    K ^ (2 * Fintype.card ι) = 0 := by
  let p : R[X] := K.charpoly - X ^ Fintype.card ι
  have hmap : p.map f = 0 := by
    have h := (K.map f).isNilpotent_charpoly_sub_pow_of_isNilpotent hred
    have hz := (isNilpotent_iff_eq_zero.mp h)
    simpa [p, Polynomial.map_sub, Polynomial.map_pow, Matrix.charpoly_map] using hz
  have hFrob : p.map (frobenius R 2) = 0 := by
    ext k
    rw [Polynomial.coeff_map, Polynomial.coeff_zero, frobenius_def]
    apply hsq
    rw [← Polynomial.coeff_map, hmap, Polynomial.coeff_zero]
  have hp : p ^ 2 = 0 := by
    rw [← Polynomial.map_frobenius_expand 2, Polynomial.map_expand,
      hFrob, map_zero]
  have hev := congrArg (aeval K : R[X] →ₐ[R] Matrix ι ι R) hp
  simp only [map_pow, map_zero, p, map_sub, Matrix.aeval_self_charpoly,
    Polynomial.aeval_X, zero_sub, neg_sq] at hev
  simpa only [pow_mul, Nat.mul_comm 2] using hev

theorem matrix_period_of_reduction
    (f : R →+* S) (hsq : ∀ a : R, f a = 0 → a ^ 2 = 0)
    (K : Matrix ι ι R) (hred : IsNilpotent (K.map f))
    (j : ℕ) (hj : 2 * Fintype.card ι ≤ 2 ^ j) :
    (1 + K) ^ (2 ^ j : ℕ) = 1 := by
  have ha : ∀ x : Matrix ι ι R, x + x = 0 := by
    intro x
    ext i k
    change x i k + x i k = 0
    have htwo : (2 : R) = 0 := by simpa using CharP.cast_eq_zero R 2
    rw [← two_mul, htwo, zero_mul]
  have hk := matrix_nilpotent_of_reduction f hsq K hred
  rw [add_pow_dyadic ha (Commute.one_left K), one_pow,
    ← Nat.add_sub_of_le hj, pow_add, hk, zero_mul, add_zero]

end CayleyHamilton

section Augmentation

variable {E : Type*} [Monoid E]

/-- Sum of the binary coefficients in a group algebra. -/
noncomputable def augmentation : MonoidAlgebra Bit E →ₐ[Bit] Bit :=
  MonoidAlgebra.lift Bit Bit E 1

@[simp] theorem augmentation_of (g : E) :
    augmentation (MonoidAlgebra.of Bit E g) = 1 := by
  simp [augmentation, MonoidAlgebra.of]

end Augmentation

section ElementaryAbelian

variable {E : Type*} [CommGroup E]

theorem elementary_square (he : ∀ g : E, g ^ 2 = 1) (x : MonoidAlgebra Bit E) :
    x ^ 2 = (augmentation x ^ 2 : Bit) • (1 : MonoidAlgebra Bit E) := by
  induction x using MonoidAlgebra.induction_on with
  | of g =>
    rw [augmentation_of, one_pow, one_smul, ← map_pow, he, map_one]
  | add x y hx hy =>
    rw [map_add, square_add_of_commute binary_add_self (Commute.all x y),
      square_add_of_commute bit_add_self (Commute.all _ _), hx, hy, add_smul]
  | smul a x hx =>
    rw [smul_pow, hx, smul_smul, map_smul, smul_eq_mul, mul_pow]

theorem augmentation_square_zero (he : ∀ g : E, g ^ 2 = 1)
    (x : MonoidAlgebra Bit E) (hx : augmentation x = 0) : x ^ 2 = 0 := by
  rw [elementary_square he, hx, zero_pow (by decide), zero_smul]

theorem elementary_abelian_period {ι : Type*} [Fintype ι] [DecidableEq ι]
    (he : ∀ g : E, g ^ 2 = 1) (K : Matrix ι ι (MonoidAlgebra Bit E))
    (hred : IsNilpotent (K.map (augmentation (E := E)))) (j : ℕ)
    (hj : 2 * Fintype.card ι ≤ 2 ^ j) :
    (1 + K) ^ (2 ^ j : ℕ) = 1 := by
  let _ : CharP (MonoidAlgebra Bit E) 2 := charP_of_injective_algebraMap (R := Bit) (by
    intro a b hab
    apply (algebraMap Bit Bit).injective
    simpa only [AlgHom.commutes] using congrArg (augmentation (E := E)) hab) 2
  exact matrix_period_of_reduction augmentation.toRingHom
    (augmentation_square_zero he) K hred j hj

end ElementaryAbelian

end QLDPCEncoding
