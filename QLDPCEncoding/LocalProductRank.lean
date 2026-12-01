import QLDPCEncoding.Algebra
import QEC.Coding.Core.Definitions
import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# Rank of a product-code word

The component checks constrain the intersections of the column and
row spaces with the two local codes. Rank-nullity on the column
space gives a rank bound in terms of those intersections.
-/

namespace QLDPCEncoding

open QEC.Coding
open scoped Matrix

noncomputable section

variable {A B C D : Type*} [Fintype A] [Fintype B] [Fintype C] [Fintype D]

private def kernelOnSubmodule {V W : Type*} [AddCommGroup V] [AddCommGroup W]
    [Module Bit V] [Module Bit W] (f : V →ₗ[Bit] W) (U : Submodule Bit V) :
    LinearMap.ker (f.comp U.subtype) ≃ₗ[Bit] (U ⊓ LinearMap.ker f : Submodule Bit V) where
  toFun x := ⟨x.1.1, x.1.2, x.2⟩
  invFun x := ⟨⟨x.1, x.2.1⟩, x.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Rank-nullity for the restriction of a linear map to a subspace. -/
theorem finrank_restriction_add_finrank_inf_ker {V W : Type*} [AddCommGroup V] [AddCommGroup W]
    [Module Bit V] [Module Bit W] [Module.Finite Bit V] (f : V →ₗ[Bit] W) (U : Submodule Bit V) :
    Module.finrank Bit (f.comp U.subtype).range + Module.finrank Bit (U ⊓ f.ker : Submodule Bit V) =
      Module.finrank Bit U := by
  rw [← (kernelOnSubmodule f U).finrank_eq]
  exact (f.comp U.subtype).finrank_range_add_finrank_ker

omit [Fintype D] in
/-- For a matrix annihilated by the product of the two local checks,
its rank is at most the sum of the ranks of the two local-code
intersections. -/
theorem rank_le_local_intersections (P : Matrix C A Bit) (Q : Matrix D B Bit) (X : Matrix A B Bit)
    (hX : P * X * Q.transpose = 0) :
    X.rank ≤
      Module.finrank Bit (X.mulVecLin.range ⊓ P.mulVecLin.ker : Submodule Bit (Bits A)) +
      Module.finrank Bit (X.transpose.mulVecLin.range ⊓ Q.mulVecLin.ker : Submodule Bit (Bits B)) := by
  classical
  let U := X.mulVecLin.range
  let f := P.mulVecLin.comp U.subtype
  have hrange : f.range = (P * X).mulVecLin.range := by
    rw [show f = P.mulVecLin.comp U.subtype from rfl, LinearMap.range_comp, Submodule.range_subtype,
      Matrix.mulVecLin_mul, LinearMap.range_comp]
  have hsplit :
      (P * X).rank + Module.finrank Bit (U ⊓ P.mulVecLin.ker : Submodule Bit (Bits A)) = X.rank := by
    change Module.finrank Bit (P * X).mulVecLin.range + _ = Module.finrank Bit U
    rw [← hrange]
    exact finrank_restriction_add_finrank_inf_ker P.mulVecLin U
  have hrow : (P * X).transpose.mulVecLin.range ≤ X.transpose.mulVecLin.range := by
    rw [Matrix.transpose_mul, Matrix.mulVecLin_mul]
    exact LinearMap.range_comp_le_range _ _
  have hnull : (P * X).transpose.mulVecLin.range ≤ Q.mulVecLin.ker := by
    have hzero : Q * (P * X).transpose = 0 := by
      have h := congrArg Matrix.transpose hX
      simpa only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_zero] using h
    rintro _ ⟨v, rfl⟩
    change (Q.mulVecLin.comp (P * X).transpose.mulVecLin) v = 0
    rw [← Matrix.mulVecLin_mul, hzero, Matrix.mulVecLin_zero, LinearMap.zero_apply]
  have h : (P * X).transpose.rank ≤
      Module.finrank Bit (X.transpose.mulVecLin.range ⊓ Q.mulVecLin.ker : Submodule Bit (Bits B)) :=
    Submodule.finrank_mono (le_inf hrow hnull)
  rw [Matrix.rank_transpose] at h
  exact hsplit.symm.trans_le ((Nat.add_le_add_right h _).trans_eq (Nat.add_comm _ _))

variable {I : Type*} [Fintype I]

/-- A subspace spanned by vectors within the specified Hamming budget. -/
def IsSpannedByLowWeight (U : Submodule Bit (Bits I)) (weight : ℕ) : Prop :=
  U = Submodule.span Bit {x | x ∈ U ∧ HammingWeight x ≤ weight}

/-- The intersection bound on positive-dimensional subspaces spanned
by low-weight vectors, up to the stated dimension. -/
def HasSparseIntersectionGap (S : Submodule Bit (Bits I)) (weight rankBound : ℕ) : Prop :=
  ∀ U : Submodule Bit (Bits I), IsSpannedByLowWeight U weight →
    0 < Module.finrank Bit U → Module.finrank Bit U ≤ rankBound →
    2 * Module.finrank Bit (U ⊓ S : Submodule Bit (Bits I)) < Module.finrank Bit U

omit [Fintype D] in
/-- A low-rank product-kernel matrix with low-weight spanning vectors
on both sides must be zero under the two intersection bounds. -/
theorem productKernel_eq_zero_of_sparse_spans
    (P : Matrix C A Bit) (Q : Matrix D B Bit) (X : Matrix A B Bit) (hX : P * X * Q.transpose = 0)
    (wA wB k : ℕ) (hRank : X.rank ≤ k)
    (hP : HasSparseIntersectionGap P.mulVecLin.ker wA k)
    (hQ : HasSparseIntersectionGap Q.mulVecLin.ker wB k)
    (hA : IsSpannedByLowWeight X.mulVecLin.range wA)
    (hB : IsSpannedByLowWeight X.transpose.mulVecLin.range wB) : X = 0 := by
  classical
  by_contra hn
  have hp : 0 < X.rank := by
    apply Nat.pos_of_ne_zero
    intro h
    apply hn
    have hz : X.mulVecLin = 0 := LinearMap.range_eq_bot.mp (Submodule.finrank_eq_zero.mp h)
    apply Matrix.toLin'.injective
    change X.mulVecLin = (0 : Matrix A B Bit).mulVecLin
    rw [hz, Matrix.mulVecLin_zero]
  have hA' := hP _ hA hp hRank
  have hbRank : Module.finrank Bit X.transpose.mulVecLin.range = X.rank := Matrix.rank_transpose X
  have hB' := hQ _ hB (hbRank.symm ▸ hp) (hbRank.symm ▸ hRank)
  rw [hbRank] at hB'
  have h := rank_le_local_intersections P Q X hX
  change 2 * Module.finrank Bit (X.mulVecLin.range ⊓ P.mulVecLin.ker : Submodule Bit (Bits A)) <
    X.rank at hA'
  omega

end

end QLDPCEncoding
