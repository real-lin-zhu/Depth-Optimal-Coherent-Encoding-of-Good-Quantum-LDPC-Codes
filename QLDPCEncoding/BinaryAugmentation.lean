import QLDPCEncoding.Algebra
import Mathlib.Algebra.CharP.Algebra
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Algebra.Polynomial.Expand
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff

namespace QLDPCEncoding

section Augmentation

variable {E : Type*} [Monoid E]

/-- Sum of the binary coefficients in a group algebra. -/
noncomputable def augmentation : MonoidAlgebra Bit E →ₐ[Bit] Bit :=
  MonoidAlgebra.lift Bit Bit E 1

@[simp] theorem augmentation_of (g : E) :
    augmentation (MonoidAlgebra.of Bit E g) = 1 := by
  simp [augmentation, MonoidAlgebra.of]

end Augmentation

end QLDPCEncoding
