import QLDPCEncoding.CNOTTranspose
import QLDPCEncoding.OppositeRegular

/-! Binary lifts for normalized pivot matrices. -/

namespace QLDPCEncoding

noncomputable section

open scoped Matrix

section GroupPivot

variable {G J : Type*} [Group G] [Finite G] [Fintype J] [DecidableEq J]

/-- Lift a binary change of labels without translating the address. -/
def liftBinaryUnit (U : (Matrix J J Bit)ˣ) : (Matrix J J (MonoidAlgebra Bit G))ˣ :=
  Units.map (algebraMap Bit (MonoidAlgebra Bit G)).mapMatrix.toMonoidHom U

/-- The inverse of the augmented pivot, lifted at the identity address. -/
def inverseAugmentationUnit (M : (Matrix J J (MonoidAlgebra Bit G))ˣ) :
    (Matrix J J (MonoidAlgebra Bit G))ˣ :=
  liftBinaryUnit ((Units.map (augmentation (E := G)).toRingHom.mapMatrix.toMonoidHom M)⁻¹)

end GroupPivot

end

end QLDPCEncoding
