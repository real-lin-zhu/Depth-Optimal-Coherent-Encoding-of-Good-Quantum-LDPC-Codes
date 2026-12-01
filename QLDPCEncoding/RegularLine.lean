import QLDPCEncoding.Lines
import QLDPCEncoding.SubgroupPeriod

/-!
# Group-algebra matrices on labelled address registers

The coefficient coordinates identify multiplication of group-algebra
matrices with composition of their binary line maps.
-/

namespace QLDPCEncoding

open scoped Matrix

noncomputable section

variable {G I J K : Type*} [Group G] [Finite G]

/-- Read all coefficients of a word in the group algebra. -/
def lineOfCoefficients : (I → MonoidAlgebra Bit G) ≃ₗ[Bit] Line I G where
  toFun x p := (x p.1).coeff p.2
  invFun x i := MonoidAlgebra.ofCoeff (Finsupp.equivFunOnFinite.symm (fun g => x (i, g)))
  left_inv x := by
    funext i
    exact congrArg MonoidAlgebra.ofCoeff (Finsupp.equivFunOnFinite_symm_coe (x i).coeff)
  right_inv x := by
    funext p
    rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] theorem lineOfCoefficients_apply (x : I → MonoidAlgebra Bit G) (i : I) (g : G) :
    lineOfCoefficients x (i, g) = (x i).coeff g := rfl

@[simp] theorem lineOfCoefficients_symm_coeff (x : Line I G) (i : I) (g : G) :
    (lineOfCoefficients.symm x i).coeff g = x (i, g) := rfl

variable [Fintype I]

/-- Binary regular action of a rectangular group-algebra matrix. -/
def regularLine (M : Matrix J I (MonoidAlgebra Bit G)) : Line I G →ₗ[Bit] Line J G where
  toFun x := lineOfCoefficients (M.mulVec (lineOfCoefficients.symm x))
  map_add' x y := by rw [map_add, Matrix.mulVec_add, map_add]
  map_smul' a x := by simp only [map_smul, Matrix.mulVec_smul, RingHom.id_apply]

@[simp] theorem regularLine_zero : regularLine (0 : Matrix J I (MonoidAlgebra Bit G)) = 0 := by
  ext x
  simp [regularLine]

theorem regularLine_add (M N : Matrix J I (MonoidAlgebra Bit G)) :
    regularLine (M + N) = regularLine M + regularLine N := by
  apply LinearMap.ext
  intro x
  simp [regularLine, Matrix.add_mulVec]

theorem regularLine_mul [Fintype J] (M : Matrix K J (MonoidAlgebra Bit G))
    (N : Matrix J I (MonoidAlgebra Bit G)) :
    regularLine (M * N) = (regularLine M).comp (regularLine N) := by
  apply LinearMap.ext
  intro x
  change lineOfCoefficients ((M * N).mulVec (lineOfCoefficients.symm x)) =
    lineOfCoefficients (M.mulVec (lineOfCoefficients.symm
      (lineOfCoefficients (N.mulVec (lineOfCoefficients.symm x)))))
  rw [LinearEquiv.symm_apply_apply, Matrix.mulVec_mulVec]

@[simp] theorem regularLine_one [DecidableEq I] :
    regularLine (1 : Matrix I I (MonoidAlgebra Bit G)) = LinearMap.id := by
  apply LinearMap.ext
  intro x
  change lineOfCoefficients ((1 : Matrix I I (MonoidAlgebra Bit G)).mulVec
      (lineOfCoefficients.symm x)) = x
  rw [Matrix.one_mulVec, LinearEquiv.apply_symm_apply]

/-- Composition and powers of the square regular address maps. -/
def regularLineHom [DecidableEq I] :
    Matrix I I (MonoidAlgebra Bit G) →+* Module.End Bit (Line I G) where
  toFun := regularLine
  map_one' := regularLine_one
  map_mul' := regularLine_mul
  map_zero' := regularLine_zero
  map_add' := regularLine_add

/-- An invertible group-algebra matrix acts by a reversible binary line map. -/
def regularLineUnit [DecidableEq I] (M : (Matrix I I (MonoidAlgebra Bit G))ˣ) :
    Line I G ≃ₗ[Bit] Line I G :=
  LinearEquiv.ofLinearMap (regularLine (↑M)) (regularLine (↑M⁻¹))
    (by rw [← regularLine_mul, Units.mul_inv, regularLine_one])
    (by rw [← regularLine_mul, Units.inv_mul, regularLine_one])

theorem regularLine_subgroup_period [DecidableEq I] (E : Subgroup G)
    (hG : IsPGroup 2 G) (hE : ∀ e : E, e ^ 2 = 1)
    (K : Matrix I I (MonoidAlgebra Bit G)) (hK : K.map (augmentation (E := G)) = 0)
    (j : ℕ) (hj : 2 * (Fintype.card I * Nat.card (G ⧸ E)) ≤ 2 ^ j) :
    regularLine (1 + K) ^ (2 ^ j : ℕ) = 1 := by
  have h := congrArg (regularLineHom (I := I) (G := G))
    (subgroup_dyadic_period E hG hE K hK j hj)
  rw [map_pow, map_one] at h
  exact h

end

end QLDPCEncoding
