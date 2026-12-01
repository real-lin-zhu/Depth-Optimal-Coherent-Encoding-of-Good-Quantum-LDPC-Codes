import QLDPCEncoding.RegularLine
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# Rank lower bound from a normal 2-subgroup quotient

In coset coordinates, the binary quotient action is the augmentation
of the subgroup-algebra matrix. A rank-sized minor of the quotient
therefore lifts to an invertible minor over the subgroup algebra.
-/

namespace QLDPCEncoding

open scoped Matrix

noncomputable section

/-- A square binary matrix has an invertible minor whose size is its rank. -/
theorem exists_binary_rank_minor {T : Type*} [Fintype T] [DecidableEq T] (A : Matrix T T Bit) :
    ∃ rows cols : Fin A.rank ↪ T, IsUnit (A.submatrix rows cols) := by
  classical
  obtain ⟨κ, a, ha, hspan, hli⟩ := exists_linearIndependent' Bit A.col
  let _ : Finite κ := Finite.of_injective a ha
  let _ : Fintype κ := Fintype.ofFinite κ
  have hκ : A.rank = Fintype.card κ := by
    rw [Matrix.rank_eq_finrank_span_cols, ← hspan]
    exact finrank_span_eq_card hli
  let e : Fin A.rank ≃ κ := Fintype.equivOfCardEq (by simpa using hκ)
  let cols := e.toEmbedding.trans ⟨a, ha⟩
  let B := A.submatrix id cols
  have hB : LinearIndependent Bit B.col := hli.comp e e.injective
  have hs : Function.Surjective Bᵀ.mulVec := by
    change Function.Surjective Bᵀ.mulVecLin
    apply LinearMap.range_eq_top.mp
    apply Submodule.eq_top_of_finrank_eq
    change Bᵀ.rank = Module.finrank Bit (_ → Bit)
    rw [Matrix.rank_transpose]
    exact LinearMap.finrank_range_of_inj (f := B.mulVecLin) (Matrix.mulVec_injective_iff.mpr hB)
  obtain ⟨rows, hr⟩ := exists_binary_column_minor Bᵀ hs
  refine ⟨rows, cols, (Matrix.isUnit_transpose _).mp ?_⟩
  exact Matrix.mulVec_surjective_iff_isUnit.mp hr

private theorem regularLine_rank_ge_of_minor {H T U : Type*} [Group H] [Finite H]
    [Fintype T] [Fintype U] [DecidableEq T] [DecidableEq U]
    (M : Matrix T T (MonoidAlgebra Bit H)) (rows cols : U ↪ T) (hunit : IsUnit (M.submatrix rows cols)) :
    Nat.card H * Fintype.card U ≤ Module.finrank Bit (regularLine M).range := by
  obtain ⟨u, hu⟩ := hunit
  let pad := regularLine (pivotProjection (G := H) cols).transpose
  let f := (regularLine M).comp pad
  have hcomp : (regularLine (pivotProjection (G := H) rows)).comp f = (regularLineUnit u).toLinearMap := by
    dsimp only [f, pad]
    rw [← regularLine_mul M, ← regularLine_mul, mul_pivotProjection_transpose, pivotProjection_mul]
    change regularLine (M.submatrix rows cols) = _
    rw [← hu]
    rfl
  have hf : Function.Injective f := by
    intro x y h
    apply (regularLineUnit u).injective
    change (regularLineUnit u).toLinearMap x = (regularLineUnit u).toLinearMap y
    rw [← hcomp]
    exact congrArg (regularLine (pivotProjection (G := H) rows)) h
  let _ : Fintype H := Fintype.ofFinite H
  calc
    _ = Module.finrank Bit (Line U H) := by rw [Module.finrank_fintype_fun_eq_card, Fintype.card_prod,
      Nat.card_eq_fintype_card, Nat.mul_comm]
    _ = Module.finrank Bit f.range := (LinearMap.finrank_range_of_inj hf).symm
    _ ≤ _ := Submodule.finrank_mono (LinearMap.range_comp_le_range pad (regularLine M))

variable {G I : Type*} [Group G] [Finite G] (E : Subgroup G)
    [Fintype I] [DecidableEq I]

local instance : Fintype (G ⧸ E) := Fintype.ofFinite _
local instance : DecidableEq (G ⧸ E) := Classical.decEq _

private def cosetLineCoordinates : Line I G ≃ₗ[Bit] Line (I × (G ⧸ E)) E :=
  LinearEquiv.funCongrLeft Bit Bit ((Equiv.prodAssoc I (G ⧸ E) E).trans
    ((Equiv.refl I).prodCongr (cosetAddressEquiv E)))

private theorem cosetLineCoordinates_regular (K : Matrix I I (MonoidAlgebra Bit G)) (x : Line I G) :
    cosetLineCoordinates E (regularLine K x) = regularLine (expandedRegular E K) (cosetLineCoordinates E x) := by
  funext ⟨⟨i, q⟩, u⟩
  change (cosetCoefficients E (∑ j, K i j * lineOfCoefficients.symm x j) q).coeff u =
    (∑ p : I × (G ⧸ E), cosetRegular E (K i p.1) q p.2 *
      lineOfCoefficients.symm (cosetLineCoordinates E x) p).coeff u
  have he (j : I) (r : G ⧸ E) : lineOfCoefficients.symm (cosetLineCoordinates E x) (j, r) =
      cosetCoefficients E (lineOfCoefficients.symm x j) r := by
    apply MonoidAlgebra.ext
    apply Finsupp.ext
    intro v
    rfl
  simp only [map_sum, Finset.sum_apply, Fintype.sum_prod_type, he, cosetCoefficients_mul, Matrix.mulVec, dotProduct]

private theorem expandedRegular_finrank_range (K : Matrix I I (MonoidAlgebra Bit G)) :
    Module.finrank Bit (regularLine (expandedRegular E K)).range = Module.finrank Bit (regularLine K).range := by
  let c := cosetLineCoordinates (I := I) E
  have he : (regularLine (expandedRegular E K)).comp c.toLinearMap = c.toLinearMap.comp (regularLine K) :=
    LinearMap.ext fun x => (cosetLineCoordinates_regular E K x).symm
  rw [← LinearMap.range_comp_of_range_eq_top (regularLine (expandedRegular E K)) c.range, he, LinearMap.range_comp]
  exact (Submodule.equivMapOfInjective c.toLinearMap c.injective _).finrank_eq.symm

variable [E.Normal]

private theorem quotientRegular_mulVec_coeff (x y : MonoidAlgebra Bit (G ⧸ E)) (q : G ⧸ E) :
    (quotientRegular E x).mulVec y.coeff q = (x * y).coeff q := by
  induction x using MonoidAlgebra.induction_on with
  | of a =>
    rw [quotientRegular, MonoidAlgebra.lift_of, MonoidHom.comp_apply, Matrix.permMatrixHom_apply,
      Matrix.permMatrix_mulVec]
    change y.coeff (a⁻¹ * q) = ((MonoidAlgebra.single a 1) * y).coeff q
    rw [MonoidAlgebra.coeff_single_mul_apply, one_mul]
  | add a b ha hb =>
    simp only [map_add, Matrix.add_mulVec, Pi.add_apply, add_mul, MonoidAlgebra.coeff_add, Finsupp.add_apply, ha, hb]
  | smul k a ha =>
    simp only [map_smul, Matrix.smul_mulVec, Pi.smul_apply, smul_mul_assoc, MonoidAlgebra.coeff_smul_apply, ha]

private theorem reduced_expandedRegular_mulVec (K : Matrix I I (MonoidAlgebra Bit G))
    (x : Line I (G ⧸ E)) (i : I) (q : G ⧸ E) :
    ((expandedRegular E K).map (augmentation (E := E))).mulVec x (i, q) =
      regularLine (G := G ⧸ E) (K.map (quotientAlgebra E)) x (i, q) := by
  refine (congrArg (fun T : Matrix (I × (G ⧸ E)) (I × (G ⧸ E)) Bit => T.mulVec x (i, q))
    (reduced_expandedRegular E K)).trans ?_
  change (∑ p : I × (G ⧸ E), quotientRegular E (quotientAlgebra E (K i p.1)) q p.2 * x p) =
    (∑ j, quotientAlgebra E (K i j) * lineOfCoefficients.symm x j).coeff q
  rw [Fintype.sum_prod_type, MonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
  apply Finset.sum_congr rfl
  intro j _
  exact quotientRegular_mulVec_coeff E (quotientAlgebra E (K i j)) (lineOfCoefficients.symm x j) q

private theorem reduced_expandedRegular_mulVecLin (K : Matrix I I (MonoidAlgebra Bit G)) :
    ((expandedRegular E K).map (augmentation (E := E))).mulVecLin =
      regularLine (G := G ⧸ E) (K.map (quotientAlgebra E)) := by
  apply LinearMap.ext
  intro x
  funext ⟨i, q⟩
  exact reduced_expandedRegular_mulVec E K x i q

/-- The binary rank of the quotient action times the subgroup order is
a lower bound on the binary rank of the original action. -/
theorem regularLine_quotient_rank_le (hE : IsPGroup 2 E) (K : Matrix I I (MonoidAlgebra Bit G)) :
    Nat.card E * Module.finrank Bit (regularLine (K.map (quotientAlgebra E))).range ≤
      Module.finrank Bit (regularLine K).range := by
  let M := expandedRegular E K
  let A := M.map (augmentation (E := E))
  obtain ⟨rows, cols, hm⟩ := exists_binary_rank_minor A
  have hu : IsUnit (M.submatrix rows cols) := (isUnit_iff_isUnit_augmentation hE _).mpr hm
  have h := regularLine_rank_ge_of_minor M rows cols hu
  rw [Fintype.card_fin, expandedRegular_finrank_range E K] at h
  change Nat.card E * Module.finrank Bit A.mulVecLin.range ≤ _ at h
  rwa [reduced_expandedRegular_mulVecLin E K] at h

theorem regularLine_quotient_power_rank_le (hE : IsPGroup 2 E) (K : Matrix I I (MonoidAlgebra Bit G)) (j : ℕ) :
    Nat.card E * Module.finrank Bit (regularLine ((K.map (quotientAlgebra E)) ^ j)).range ≤
      Module.finrank Bit (regularLine (K ^ j)).range := by
  have h := regularLine_quotient_rank_le E hE (K ^ j)
  change Nat.card E * Module.finrank Bit (regularLine ((quotientAlgebra E).toRingHom.mapMatrix (K ^ j))).range ≤ _ at h
  rwa [map_pow] at h

end

end QLDPCEncoding
