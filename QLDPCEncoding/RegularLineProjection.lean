import QLDPCEncoding.OppositeRegular

/-!
# Physical coordinate selections in the two regular actions

Coordinate projections have coefficients zero and one at the identity
address. Their transposes put a subregister back into the physical line.
Address-independent binary matrices act locally in either regular action.
-/

namespace QLDPCEncoding

noncomputable section

open scoped Matrix

variable {G I J K : Type*} [Group G] [Fintype G] [Fintype I]

theorem regularLine_injective [DecidableEq I] :
    Function.Injective (regularLine (G := G) (I := I) (J := J)) := by
  intro M N h
  apply Matrix.ext
  intro j i
  let x : I → MonoidAlgebra Bit G := Pi.single i 1
  have he := congrArg lineOfCoefficients.symm (DFunLike.congr_fun h (lineOfCoefficients x))
  change lineOfCoefficients.symm (lineOfCoefficients (M.mulVec
    (lineOfCoefficients.symm (lineOfCoefficients x)))) =
    lineOfCoefficients.symm (lineOfCoefficients (N.mulVec
      (lineOfCoefficients.symm (lineOfCoefficients x)))) at he
  simp only [LinearEquiv.symm_apply_apply, x, Matrix.mulVec_single_one, Matrix.col_apply] at he
  exact congrFun he j

theorem regularLine_local (M : Matrix J I Bit) :
    regularLine (M.map (algebraMap Bit (MonoidAlgebra Bit G))) = atAddresses (G := G) M.mulVecLin := by
  apply LinearMap.ext
  intro x
  funext ⟨j, g⟩
  change (∑ i, MonoidAlgebra.single 1 (M j i) * lineOfCoefficients.symm x i).coeff g =
    ∑ i, M j i * x (i, g)
  rw [MonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
  simp only [MonoidAlgebra.coeff_single_one_mul, lineOfCoefficients_symm_coeff]

theorem rightRegularLine_local (M : Matrix J I Bit) :
    rightRegularLine (M.map (algebraMap Bit (MonoidAlgebra Bit G))) = atAddresses (G := G) M.mulVecLin := by
  rw [rightRegularLine, regularLine_local]
  apply LinearMap.ext
  intro x
  funext ⟨j, g⟩
  change (∑ i, M j i * x (i, (g⁻¹)⁻¹)) = ∑ i, M j i * x (i, g)
  simp only [inv_inv]

variable [DecidableEq J]

theorem regularLine_pivotPadding_on (e : I ↪ J) (x : Line I G) (i : I) (g : G) :
    regularLine (pivotProjection (G := G) e).transpose x (e i, g) = x (i, g) := by
  classical
  change (∑ k, pivotProjection (G := G) e k (e i) * lineOfCoefficients.symm x k).coeff g = _
  rw [Finset.sum_eq_single i]
  · simp [pivotProjection]
  · intro k _ hki
    simp [pivotProjection, e.injective.eq_iff, hki]
  · simp

theorem regularLine_pivotPadding_off (e : I ↪ J) (x : Line I G) (j : J) (g : G)
    (h : j ∉ Set.range e) :
    regularLine (pivotProjection (G := G) e).transpose x (j, g) = 0 := by
  change (∑ i, pivotProjection (G := G) e i j * lineOfCoefficients.symm x i).coeff g = _
  have hn (i : I) : e i ≠ j := fun he => h ⟨i, he⟩
  simp [pivotProjection, hn]

theorem rightRegularLine_pivotPadding_on (e : I ↪ J) (x : Line I G) (i : I) (g : G) :
    rightRegularLine (pivotProjection (G := G) e).transpose x (e i, g) = x (i, g) := by
  change regularLine (pivotProjection (G := G) e).transpose (reverseAddress x) (e i, g⁻¹) = _
  rw [regularLine_pivotPadding_on, reverseAddress_apply, inv_inv]

theorem rightRegularLine_pivotPadding_off (e : I ↪ J) (x : Line I G) (j : J) (g : G)
    (h : j ∉ Set.range e) :
    rightRegularLine (pivotProjection (G := G) e).transpose x (j, g) = 0 :=
  regularLine_pivotPadding_off e (reverseAddress x) j g⁻¹ h

variable [Fintype J]

theorem pivotProjections_mul_transpose_of_disjoint [Fintype K]
    (e : I ↪ J) (f : K ↪ J) (h : ∀ i k, e i ≠ f k) :
    pivotProjection (G := G) e * (pivotProjection (G := G) f).transpose = 0 := by
  classical
  rw [mul_pivotProjection_transpose]
  ext i k
  simp [pivotProjection, h]

theorem regularLine_pivotProjection_apply (e : I ↪ J) (x : Line J G) (i : I) (g : G) :
    regularLine (pivotProjection e) x (i, g) = x (e i, g) := by
  change (∑ j, pivotProjection (G := G) e i j * lineOfCoefficients.symm x j).coeff g = _
  have h : (∑ j, pivotProjection (G := G) e i j * lineOfCoefficients.symm x j) =
      lineOfCoefficients.symm x (e i) := by
    simp only [pivotProjection, Matrix.of_apply, ite_mul, one_mul, zero_mul]
    simp
  rw [h, lineOfCoefficients_symm_coeff]

theorem rightRegularLine_pivotProjection_apply (e : I ↪ J) (x : Line J G) (i : I) (g : G) :
    rightRegularLine (pivotProjection e) x (i, g) = x (e i, g) := by
  change regularLine (pivotProjection e) (reverseAddress x) (i, g⁻¹) = _
  rw [regularLine_pivotProjection_apply, reverseAddress_apply, inv_inv]

theorem regularLine_apply_of_identity_row (M : Matrix J J (MonoidAlgebra Bit G))
    (i : J) (h : ∀ j, M i j = (1 : Matrix J J (MonoidAlgebra Bit G)) i j)
    (x : Line J G) (g : G) : regularLine M x (i, g) = x (i, g) := by
  have he : regularLine M x (i, g) =
      regularLine (1 : Matrix J J (MonoidAlgebra Bit G)) x (i, g) := by
    change (∑ j, M i j * lineOfCoefficients.symm x j).coeff g =
      (∑ j, (1 : Matrix J J (MonoidAlgebra Bit G)) i j * lineOfCoefficients.symm x j).coeff g
    simp only [h]
  rw [he, regularLine_one]
  rfl

/-- Two complementary selections and their zero extensions sum to the identity. -/
theorem pivotProjection_partition [Fintype K] (e : I ↪ J) (f : K ↪ J) (h : ∀ i k, e i ≠ f k)
    (hcover : ∀ j, j ∈ Set.range e ∨ j ∈ Set.range f) :
    (pivotProjection (G := G) e).transpose * pivotProjection (G := G) e +
      (pivotProjection (G := G) f).transpose * pivotProjection (G := G) f = 1 := by
  apply regularLine_injective
  rw [regularLine_add, regularLine_mul, regularLine_mul, regularLine_one]
  apply LinearMap.ext
  intro x
  funext ⟨j, g⟩
  simp only [LinearMap.add_apply, LinearMap.comp_apply, Pi.add_apply, LinearMap.id_apply]
  rcases hcover j with ⟨i, rfl⟩ | ⟨k, rfl⟩
  · rw [regularLine_pivotPadding_on, regularLine_pivotProjection_apply,
      regularLine_pivotPadding_off f _ _ _ (fun ⟨k, hk⟩ => h i k hk.symm), add_zero]
  · rw [regularLine_pivotPadding_on, regularLine_pivotProjection_apply,
      regularLine_pivotPadding_off e _ _ _ (fun ⟨i, hi⟩ => h i k hi), zero_add]

end

end QLDPCEncoding
