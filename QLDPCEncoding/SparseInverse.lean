import QLDPCEncoding.CNOTTranspose
import QLDPCEncoding.OppositeRegular
import QLDPCEncoding.SparseMatrix

/-!
# Resource bounds for the inverse-addition circuit

The normalization lifts the inverse of the augmented pivot. The two
period bounds apply to both regular actions. A binary load of any shape
is compiled with the same matching bound as a normalized round.
-/

namespace QLDPCEncoding

noncomputable section

open scoped Matrix

namespace CNOTProgram

variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

def inverseRoundMatrix (M N : Bits J ≃ₗ[Bit] Bits J) : Matrix J J Bit :=
  LinearMap.toMatrix' (N.toLinearMap * M.toLinearMap)

def inverseLoadMatrix (N : Bits J ≃ₗ[Bit] Bits J) (W : Bits I →ₗ[Bit] Bits J) : Matrix J I Bit :=
  LinearMap.toMatrix' (N.toLinearMap.comp W)

/-- Schedule the actual nonzero entries of the normalized round and load. -/
def sparseInverseAdder (M N : Bits J ≃ₗ[Bit] Bits J) (W : Bits I →ₗ[Bit] Bits J) (T : ℕ) :
    CNOTProgram I J :=
  inverseAdder (SparseLayers.ofMatrix (inverseRoundMatrix M N))
    (SparseLayers.ofMatrix (inverseLoadMatrix N W)) T

theorem run_sparseInverseAdder (M N : Bits J ≃ₗ[Bit] Bits J) (W : Bits I →ₗ[Bit] Bits J)
    (j : ℕ) (hperiod : (N.toLinearMap * M.toLinearMap) ^ (2 ^ j : ℕ) = 1)
    (x : Bits I) (y : Bits J) (w : Bits J × Bits J) :
    run (sparseInverseAdder M N W (2 ^ j)) (x, y, w) = (x, y + M.symm (W x), w) := by
  have hU : (SparseLayers.ofMatrix (inverseRoundMatrix M N)).linear =
      N.toLinearMap * M.toLinearMap := by
    rw [SparseLayers.linear_ofMatrix, inverseRoundMatrix, ← Matrix.toLin'_apply', Matrix.toLin'_toMatrix']
  have hV : (SparseLayers.ofMatrix (inverseLoadMatrix N W)).linear = N.toLinearMap.comp W := by
    rw [SparseLayers.linear_ofMatrix, inverseLoadMatrix, ← Matrix.toLin'_apply', Matrix.toLin'_toMatrix']
  exact run_inverseAdder_exact M N W _ _ j hU hV (by rwa [hU]) x y w

theorem gateCount_sparseInverseAdder (M N : Bits J ≃ₗ[Bit] Bits J) (W : Bits I →ₗ[Bit] Bits J)
    (T : ℕ) : (sparseInverseAdder M N W T).gateCount =
      4 * T * matrixWeight (inverseRoundMatrix M N) + 2 * matrixWeight (inverseLoadMatrix N W) +
        2 * Fintype.card J := by
  rw [sparseInverseAdder, gateCount_inverseAdder, SparseLayers.gateCount_ofMatrix,
    SparseLayers.gateCount_ofMatrix]

theorem depth_sparseInverseAdder (M N : Bits J ≃ₗ[Bit] Bits J) (W : Bits I →ₗ[Bit] Bits J)
    (T : ℕ) : (sparseInverseAdder M N W T).length =
      4 * T * matrixLayerBound (inverseRoundMatrix M N) +
        2 * matrixLayerBound (inverseLoadMatrix N W) + 2 := by
  rw [sparseInverseAdder, depth_inverseAdder, SparseLayers.length_ofMatrix, SparseLayers.length_ofMatrix]

theorem run_transpose_sparseInverseAdder (M N : Bits J ≃ₗ[Bit] Bits J)
    (W : Bits I →ₗ[Bit] Bits J) (j : ℕ)
    (hperiod : (N.toLinearMap * M.toLinearMap) ^ (2 ^ j : ℕ) = 1) (z : Bits (Wires I J)) :
    let s := stateEquiv (I := I) (J := J) z
    let gates := CNOT.transposeLayers (sparseInverseAdder M N W (2 ^ j)).emit
    stateEquiv (CNOT.run gates.flatten z) =
      (s.1 + transpose (M.symm.toLinearMap.comp W) s.2.1, s.2.1, s.2.2) :=
  run_transpose_emit _ _ (run_sparseInverseAdder M N W j hperiod) z

end CNOTProgram

section GroupPivot

variable {G J : Type*} [Group G] [Finite G] [Fintype J] [DecidableEq J]

/-- Lift a binary change of labels without translating the address. -/
def liftBinaryUnit (U : (Matrix J J Bit)ˣ) : (Matrix J J (MonoidAlgebra Bit G))ˣ :=
  Units.map (algebraMap Bit (MonoidAlgebra Bit G)).mapMatrix.toMonoidHom U

/-- The inverse of the augmented pivot, lifted at the identity address. -/
def inverseAugmentationUnit (M : (Matrix J J (MonoidAlgebra Bit G))ˣ) :
    (Matrix J J (MonoidAlgebra Bit G))ˣ :=
  liftBinaryUnit ((Units.map (augmentation (E := G)).toRingHom.mapMatrix.toMonoidHom M)⁻¹)

theorem inverseAugmentation_residual (M : (Matrix J J (MonoidAlgebra Bit G))ˣ) :
    ((inverseAugmentationUnit M).val * M.val - 1).map (augmentation (E := G)) = 0 := by
  let f : Matrix J J (MonoidAlgebra Bit G) →+* Matrix J J Bit :=
    (augmentation (E := G)).toRingHom.mapMatrix
  let g : Matrix J J Bit →+* Matrix J J (MonoidAlgebra Bit G) :=
    (algebraMap Bit (MonoidAlgebra Bit G)).mapMatrix
  let Q := Units.map f.toMonoidHom M
  have hfg (B : Matrix J J Bit) : f (g B) = B := by
    apply Matrix.ext
    intro i j
    exact (augmentation (E := G)).commutes (B i j)
  change f (g (Q⁻¹).val * M.val - 1) = 0
  rw [map_sub, map_mul, map_one, hfg]
  change (Q⁻¹).val * Q.val - 1 = 0
  rw [Units.inv_mul, sub_self]

/-- Either of the two bounds in the manuscript allows this dyadic period. -/
def inversePeriodBound (G : Type*) [Group G] (r T : ℕ) : Prop :=
  (∃ ell, augmentationIdeal G ^ ell = ⊥ ∧ ell ≤ T) ∨
    (∃ E : Subgroup G, (∀ e : E, e ^ 2 = 1) ∧ 2 * (r * Nat.card (G ⧸ E)) ≤ T)

theorem inverseAugmentation_period (M : (Matrix J J (MonoidAlgebra Bit G))ˣ)
    (hG : IsPGroup 2 G) (j : ℕ) (h : inversePeriodBound G (Fintype.card J) (2 ^ j)) :
    ((inverseAugmentationUnit M).val * M.val) ^ (2 ^ j : ℕ) = 1 := by
  let K := (inverseAugmentationUnit M).val * M.val - 1
  have hk : K.map (augmentation (E := G)) = 0 := inverseAugmentation_residual M
  have he : 1 + K = (inverseAugmentationUnit M).val * M.val := by
    dsimp only [K]
    abel
  rw [← he]
  rcases h with ⟨ell, hnil, hle⟩ | ⟨E, hE, hle⟩
  · exact dyadic_period_of_augmentationIdeal_power K hk ell j hnil hle
  · exact subgroup_dyadic_period E hG hE K hk j hle

private theorem map_inverseAugmentation_period
    {R : Type*} [Semiring R] (f : Matrix J J (MonoidAlgebra Bit G) →+* R)
    (M : (Matrix J J (MonoidAlgebra Bit G))ˣ) (hG : IsPGroup 2 G)
    (j : ℕ) (h : inversePeriodBound G (Fintype.card J) (2 ^ j)) :
    (f (inverseAugmentationUnit M).val * f M.val) ^ (2 ^ j : ℕ) = 1 := by
  have he := congrArg f (inverseAugmentation_period M hG j h)
  rwa [map_pow, map_mul, map_one] at he

end GroupPivot

namespace CNOTProgram

variable {G I J : Type} [Group G] [Fintype G] [DecidableEq G]
  [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

theorem regularLine_inverseAugmentation_period
    (M : (Matrix J J (MonoidAlgebra Bit G))ˣ) (hG : IsPGroup 2 G) (j : ℕ)
    (h : inversePeriodBound G (Fintype.card J) (2 ^ j)) :
    ((regularLineUnit (inverseAugmentationUnit M)).toLinearMap *
      (regularLineUnit M).toLinearMap) ^ (2 ^ j : ℕ) = 1 :=
  map_inverseAugmentation_period regularLineHom M hG j h

theorem rightRegularLine_inverseAugmentation_period
    (M : (Matrix J J (MonoidAlgebra Bit G))ˣ) (hG : IsPGroup 2 G) (j : ℕ)
    (h : inversePeriodBound G (Fintype.card J) (2 ^ j)) :
    ((rightRegularLineUnit (inverseAugmentationUnit M)).toLinearMap *
      (rightRegularLineUnit M).toLinearMap) ^ (2 ^ j : ℕ) = 1 :=
  map_inverseAugmentation_period rightRegularLineHom M hG j h

/-- Inverse addition for a left pivot and an arbitrary binary load. The
general sparse compiler gives the explicit size and depth bounds. -/
theorem run_leftSparseInverseAdder (M : (Matrix J J (MonoidAlgebra Bit G))ˣ)
    (W : Bits I →ₗ[Bit] Line J G) (hG : IsPGroup 2 G) (j : ℕ)
    (h : inversePeriodBound G (Fintype.card J) (2 ^ j))
    (x : Bits I) (y : Line J G) (w : Line J G × Line J G) :
    run (sparseInverseAdder (regularLineUnit M) (regularLineUnit (inverseAugmentationUnit M))
      W (2 ^ j)) (x, y, w) = (x, y + regularLine (M⁻¹).val (W x), w) :=
  run_sparseInverseAdder _ _ W j (regularLine_inverseAugmentation_period M hG j h) x y w

/-- The corresponding right inverse addition with the same resource bounds. -/
theorem run_rightSparseInverseAdder (M : (Matrix J J (MonoidAlgebra Bit G))ˣ)
    (W : Bits I →ₗ[Bit] Line J G) (hG : IsPGroup 2 G) (j : ℕ)
    (h : inversePeriodBound G (Fintype.card J) (2 ^ j))
    (x : Bits I) (y : Line J G) (w : Line J G × Line J G) :
    run (sparseInverseAdder (rightRegularLineUnit M) (rightRegularLineUnit (inverseAugmentationUnit M))
      W (2 ^ j)) (x, y, w) = (x, y + rightRegularLine (M⁻¹).val (W x), w) :=
  run_sparseInverseAdder _ _ W j (rightRegularLine_inverseAugmentation_period M hG j h) x y w

end CNOTProgram

end

end QLDPCEncoding
