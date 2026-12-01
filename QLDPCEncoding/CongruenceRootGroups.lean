import QLDPCEncoding.CongruenceEvenScalars
import QLDPCEncoding.CongruenceShearGeometry

/-!
# The two-coordinate radical in the congruence seed

Two entries in one column give commuting even transvections. An even
elementary operation in the other two indices normalizes this group
and acts by a shear on its cyclic coordinates.
-/

namespace QLDPCEncoding.CongruenceSeed

open Matrix

variable {I : Type*} [Fintype I] [DecidableEq I] {t : ℕ}

theorem evenTransvection_matrix {a b : I} (hab : a ≠ b) (x : EvenEntry t) :
    (evenTransvection hab x).1.1 = 1 + Matrix.single a b x.1 :=
  Matrix.SpecialLinearGroup.transvection_coe hab x.1

/-- The elementary matrix with even coefficient `2 * z`. -/
def evenIntegerTransvection (t : ℕ) {a b : I} (hab : a ≠ b) (z : ℤ) : Group I t :=
  evenTransvection hab (evenScalarEntry t (z : ZMod (2 ^ t)))

theorem evenIntegerTransvection_matrix {a b : I} (hab : a ≠ b) (z : ℤ) :
    (evenIntegerTransvection t hab z).1.1 = 1 + Matrix.single a b (2 * (z : Coeff t)) := by
  rw [evenIntegerTransvection, evenTransvection_matrix]
  simp only [evenScalarEntry, evenScalar_intCast]

theorem evenIntegerTransvection_add {a b : I} (hab : a ≠ b) (x y : ℤ) :
    evenIntegerTransvection t hab (x + y) = evenIntegerTransvection t hab x * evenIntegerTransvection t hab y := by
  apply Subtype.ext
  change Matrix.SpecialLinearGroup.transvection hab (evenScalar t ((x + y : ℤ) : ZMod (2 ^ t))) =
    Matrix.SpecialLinearGroup.transvection hab (evenScalar t (x : ZMod (2 ^ t))) *
      Matrix.SpecialLinearGroup.transvection hab (evenScalar t (y : ZMod (2 ^ t)))
  rw [Int.cast_add, map_add, Matrix.SpecialLinearGroup.transvection_add]

private def columnRadicalElement {a b c : I} (hac : a ≠ c) (hbc : b ≠ c)
    (x : ZMod (2 ^ t) × ZMod (2 ^ t)) : Group I t :=
  evenTransvection hac (evenScalarEntry t x.1) * evenTransvection hbc (evenScalarEntry t x.2)

private theorem columnRadicalElement_matrix {a b c : I} (hac : a ≠ c) (hbc : b ≠ c)
    (x : ZMod (2 ^ t) × ZMod (2 ^ t)) :
    (columnRadicalElement hac hbc x).1.1 = 1 + Matrix.single a c (evenScalar t x.1) + Matrix.single b c (evenScalar t x.2) := by
  change (evenTransvection hac (evenScalarEntry t x.1)).1.1 * (evenTransvection hbc (evenScalarEntry t x.2)).1.1 = _
  rw [evenTransvection_matrix, evenTransvection_matrix]
  simp [evenScalarEntry, add_mul, mul_add, hbc.symm]

/-- The abelian subgroup action of two even entries in one column. -/
def columnRadical {a b c : I} (hac : a ≠ c) (hbc : b ≠ c) :
    Multiplicative (ZMod (2 ^ t) × ZMod (2 ^ t)) →* Group I t where
  toFun x := columnRadicalElement hac hbc (Multiplicative.toAdd x)
  map_one' := by
    apply Subtype.ext
    apply Subtype.ext
    change (columnRadicalElement hac hbc (0, 0)).1.1 = 1
    rw [columnRadicalElement_matrix]
    simp
  map_mul' x y := by
    apply Subtype.ext
    apply Subtype.ext
    change (columnRadicalElement hac hbc (Multiplicative.toAdd x + Multiplicative.toAdd y)).1.1 =
      (columnRadicalElement hac hbc (Multiplicative.toAdd x)).1.1 *
        (columnRadicalElement hac hbc (Multiplicative.toAdd y)).1.1
    simp [columnRadicalElement_matrix, Matrix.single_add, add_mul, mul_add, hac.symm, hbc.symm]
    abel

theorem columnRadical_matrix {a b c : I} (hac : a ≠ c) (hbc : b ≠ c) (x : ZMod (2 ^ t) × ZMod (2 ^ t)) :
    (columnRadical hac hbc (Multiplicative.ofAdd x)).1.1 =
      1 + Matrix.single a c (evenScalar t x.1) + Matrix.single b c (evenScalar t x.2) :=
  columnRadicalElement_matrix hac hbc x

theorem columnRadical_first_axis {a b c : I} (hac : a ≠ c) (hbc : b ≠ c) (x : ZMod (2 ^ t)) :
    columnRadical hac hbc (Multiplicative.ofAdd (x, 0)) = evenTransvection hac (evenScalarEntry t x) := by
  apply Subtype.ext
  apply Subtype.ext
  rw [columnRadical_matrix, evenTransvection_matrix]
  simp [evenScalarEntry]

theorem columnRadical_second_axis {a b c : I} (hac : a ≠ c) (hbc : b ≠ c) (x : ZMod (2 ^ t)) :
    columnRadical hac hbc (Multiplicative.ofAdd (0, x)) = evenTransvection hbc (evenScalarEntry t x) := by
  apply Subtype.ext
  apply Subtype.ext
  rw [columnRadical_matrix, evenTransvection_matrix]
  simp [evenScalarEntry]

theorem columnRadical_swap {a b c : I} (hac : a ≠ c) (hbc : b ≠ c) (x : ZMod (2 ^ t) × ZMod (2 ^ t)) :
    columnRadical hbc hac (Multiplicative.ofAdd (x.2, x.1)) = columnRadical hac hbc (Multiplicative.ofAdd x) := by
  apply Subtype.ext
  apply Subtype.ext
  rw [columnRadical_matrix, columnRadical_matrix]
  change 1 + Matrix.single b c (evenScalar t x.2) + Matrix.single a c (evenScalar t x.1) = _
  abel

/-- Right multiplication by the first elementary matrix conjugates the
radical coordinates by the horizontal shear of opposite sign. -/
theorem columnRadical_mul_horizontal {a b c : I} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (z : ℤ) (x : ZMod (2 ^ t) × ZMod (2 ^ t)) :
    columnRadical hac hbc (Multiplicative.ofAdd x) * evenIntegerTransvection t hab z =
      evenIntegerTransvection t hab z * columnRadical hac hbc (Multiplicative.ofAdd (horizontalFrequencyShear (-(2 * z)) x)) := by
  apply Subtype.ext
  apply Subtype.ext
  change (columnRadical hac hbc (Multiplicative.ofAdd x)).1.1 * (evenIntegerTransvection t hab z).1.1 =
    (evenIntegerTransvection t hab z).1.1 *
      (columnRadical hac hbc (Multiplicative.ofAdd (horizontalFrequencyShear (-(2 * z)) x))).1.1
  rw [columnRadical_matrix, columnRadical_matrix, evenIntegerTransvection_matrix]
  have heven : evenScalar t (horizontalFrequencyShear (-(2 * z)) x).1 =
      evenScalar t x.1 - (2 * (z : Coeff t)) * evenScalar t x.2 := by
    change evenScalar t (x.1 + ((-(2 * z) : ℤ) : ZMod (2 ^ t)) * x.2) = _
    rw [map_add, evenScalar_int_mul]
    push_cast
    ring
  rw [heven]
  change _ = (1 + Matrix.single a b (2 * (z : Coeff t))) *
    (1 + Matrix.single a c (evenScalar t x.1 - (2 * (z : Coeff t)) * evenScalar t x.2) + Matrix.single b c (evenScalar t x.2))
  have hEntry : Matrix.single a c (evenScalar t x.1 - (2 * (z : Coeff t)) * evenScalar t x.2) =
      Matrix.single a c (evenScalar t x.1) - Matrix.single a c ((2 * (z : Coeff t)) * evenScalar t x.2) :=
    (Matrix.singleAddMonoidHom a c : Coeff t →+ Matrix I I (Coeff t)).map_sub
      (evenScalar t x.1) ((2 * (z : Coeff t)) * evenScalar t x.2)
  rw [hEntry]
  simp [add_mul, mul_add, mul_sub, hac.symm, hab.symm]
  abel

/-- Interchanging the two retained coordinates gives the vertical action. -/
theorem columnRadical_mul_vertical {a b c : I} (hba : b ≠ a) (hac : a ≠ c) (hbc : b ≠ c)
    (z : ℤ) (x : ZMod (2 ^ t) × ZMod (2 ^ t)) :
    columnRadical hac hbc (Multiplicative.ofAdd x) * evenIntegerTransvection t hba z =
      evenIntegerTransvection t hba z * columnRadical hac hbc (Multiplicative.ofAdd (verticalFrequencyShear (-(2 * z)) x)) := by
  have h := columnRadical_mul_horizontal hba hbc hac z (x.2, x.1)
  change columnRadical hbc hac (Multiplicative.ofAdd (x.2, x.1)) * evenIntegerTransvection t hba z =
    evenIntegerTransvection t hba z * columnRadical hbc hac
      (Multiplicative.ofAdd ((verticalFrequencyShear (-(2 * z)) x).2, (verticalFrequencyShear (-(2 * z)) x).1)) at h
  rw [columnRadical_swap hac hbc x, columnRadical_swap hac hbc (verticalFrequencyShear (-(2 * z)) x)] at h
  exact h

end QLDPCEncoding.CongruenceSeed
