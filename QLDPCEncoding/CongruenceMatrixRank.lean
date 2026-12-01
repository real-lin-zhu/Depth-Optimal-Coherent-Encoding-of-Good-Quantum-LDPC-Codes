import QLDPCEncoding.CongruenceMatrixPivot
import QLDPCEncoding.RegularLine
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# Ranks of the binary actions of group-algebra matrices

Matrix multiplication composes the binary actions. The kernel of
a composite is bounded by the sum of the two kernel dimensions.
Diagonal and block diagonal actions split their ranks coordinatewise.
-/

namespace QLDPCEncoding

noncomputable section

open scoped Matrix

variable {A I J K : Type*} [Ring A] [Algebra Bit A]

/-- The binary linear map given by multiplication of a column by a matrix. -/
abbrev matrixRegularAction [Fintype I] (M : Matrix J I A) : (I → A) →ₗ[Bit] J → A :=
  Matrix.mulVecBilin Bit Bit M

def matrixRegularRank [Fintype I] (M : Matrix J I A) : ℕ :=
  Module.finrank Bit (matrixRegularAction M).range

theorem matrixRegularAction_mul [Fintype I] [Fintype J]
    (M : Matrix K J A) (N : Matrix J I A) :
    matrixRegularAction (M * N) = (matrixRegularAction M).comp (matrixRegularAction N) :=
  LinearMap.ext fun x => (Matrix.mulVec_mulVec x M N).symm

@[simp] theorem matrixRegularAction_one [Fintype I] [DecidableEq I] :
    matrixRegularAction (1 : Matrix I I A) = LinearMap.id :=
  LinearMap.ext Matrix.one_mulVec

@[simp] theorem matrixRegularRank_zero [Fintype I] : matrixRegularRank (0 : Matrix J I A) = 0 := by
  rw [matrixRegularRank, show matrixRegularAction (0 : Matrix J I A) = 0 from map_zero _, LinearMap.range_zero,
    finrank_bot]

private theorem finrank_range_equiv_comp {U U' V V' : Type*}
    [AddCommGroup U] [AddCommGroup U'] [AddCommGroup V] [AddCommGroup V']
    [Module Bit U] [Module Bit U'] [Module Bit V] [Module Bit V']
    (f : U →ₗ[Bit] V) (e : U' ≃ₗ[Bit] U) (d : V ≃ₗ[Bit] V') :
    Module.finrank Bit (d.toLinearMap.comp (f.comp e.toLinearMap)).range =
      Module.finrank Bit f.range := by
  rw [LinearMap.range_comp, LinearMap.range_comp, LinearEquiv.range, Submodule.map_top,
    LinearEquiv.finrank_map_eq]

theorem matrixRegularRank_eq_regularLine {G : Type*} [Group G] [Finite G] [Fintype I]
    (M : Matrix J I (MonoidAlgebra Bit G)) :
    matrixRegularRank M = Module.finrank Bit (regularLine M).range :=
  (finrank_range_equiv_comp (matrixRegularAction M) lineOfCoefficients.symm lineOfCoefficients).symm

private theorem finrank_ker_comp_le {V : Type*} [AddCommGroup V] [Module Bit V] [Module.Finite Bit V]
    (f g : Module.End Bit V) :
    Module.finrank Bit (f.comp g).ker ≤ Module.finrank Bit f.ker + Module.finrank Bit g.ker := by
  let S := (f.comp g).ker
  let k := g.comp S.subtype
  have hr : k.range ≤ f.ker := by
    rintro _ ⟨x, rfl⟩
    exact x.property
  let e : k.ker ≃ₗ[Bit] g.ker :=
    { toFun := fun x => ⟨x.val.val, x.property⟩
      invFun := fun x => ⟨⟨x.val, by
        change f (g x.val) = 0
        rw [LinearMap.mem_ker.mp x.property, map_zero]⟩, x.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have h := k.finrank_range_add_finrank_ker
  rw [e.finrank_eq] at h
  exact h.symm.trans_le (Nat.add_le_add_right (Submodule.finrank_mono hr) _)

variable [Module.Finite Bit A]

theorem matrixRegularRank_mul_le [Fintype I] [Fintype J]
    (M : Matrix K J A) (N : Matrix J I A) :
    matrixRegularRank (M * N) ≤ matrixRegularRank M ∧
      matrixRegularRank (M * N) ≤ matrixRegularRank N := by
  rw [matrixRegularRank, matrixRegularRank, matrixRegularRank, matrixRegularAction_mul]
  constructor
  · exact Submodule.finrank_mono (LinearMap.range_comp_le_range _ _)
  · rw [LinearMap.range_comp]
    exact Submodule.finrank_map_le _ _

theorem matrixRegularRank_le_mul_add_ker [Fintype I] (M N : Matrix I I A) :
    matrixRegularRank M ≤ matrixRegularRank (M * N) + Module.finrank Bit (matrixRegularAction N).ker ∧
      matrixRegularRank N ≤ matrixRegularRank (M * N) + Module.finrank Bit (matrixRegularAction M).ker := by
  simp only [matrixRegularRank]
  rw [matrixRegularAction_mul]
  have h := finrank_ker_comp_le (matrixRegularAction M) (matrixRegularAction N)
  have hM := (matrixRegularAction M).finrank_range_add_finrank_ker
  have hN := (matrixRegularAction N).finrank_range_add_finrank_ker
  have hMN := ((matrixRegularAction M).comp (matrixRegularAction N)).finrank_range_add_finrank_ker
  omega

theorem matrixRegularRank_mul_of_leftInverse [Fintype I] [DecidableEq I]
    (M N L : Matrix I I A) (h : L * M = 1) :
    matrixRegularRank (M * N) = matrixRegularRank N := by
  apply le_antisymm (matrixRegularRank_mul_le M N).2
  have hle := (matrixRegularRank_mul_le L (M * N)).2
  rwa [← mul_assoc, h, Matrix.one_mul] at hle

theorem matrixRegularRank_mul_of_rightInverse [Fintype I] [DecidableEq I]
    (M N R : Matrix I I A) (h : N * R = 1) :
    matrixRegularRank (M * N) = matrixRegularRank M := by
  apply le_antisymm (matrixRegularRank_mul_le M N).1
  have hle := (matrixRegularRank_mul_le (M * N) R).1
  rwa [mul_assoc, h, Matrix.mul_one] at hle

omit [Module.Finite Bit A] in
theorem matrixRegularRank_reindex {I' J' : Type*} [Fintype I] [Fintype I']
    (e : J ≃ J') (d : I ≃ I') (M : Matrix J I A) :
    matrixRegularRank (Matrix.reindex e d M) = matrixRegularRank M := by
  have h : matrixRegularAction (Matrix.reindex e d M) =
      (LinearEquiv.funCongrLeft Bit A e.symm).toLinearMap.comp
        ((matrixRegularAction M).comp (LinearEquiv.funCongrLeft Bit A d).toLinearMap) :=
    LinearMap.ext fun x => Matrix.submatrix_mulVec_equiv M x e.symm d.symm
  simp only [matrixRegularRank]
  rw [h, finrank_range_equiv_comp]

private theorem finrank_range_piMap [Fintype I] (f : I → Module.End Bit A) :
    Module.finrank Bit (LinearMap.piMap f).range = ∑ i, Module.finrank Bit (f i).range := by
  classical
  let F : (LinearMap.piMap f).range →ₗ[Bit] (i : I) → (f i).range :=
    { toFun := fun x i => ⟨x.val i, by
        obtain ⟨y, hy⟩ := x.property
        exact ⟨y i, congrFun hy i⟩⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hi : Function.Injective F := by
    intro x y h
    apply Subtype.ext
    funext i
    exact congrArg Subtype.val (congrFun h i)
  have hs : Function.Surjective F := by
    intro x
    choose y hy using fun i => (x i).property
    refine ⟨⟨fun i => (x i).val, ⟨y, funext hy⟩⟩, ?_⟩
    funext i
    rfl
  exact (LinearEquiv.ofBijective F ⟨hi, hs⟩).finrank_eq.trans (Module.finrank_pi_fintype _)

theorem matrixRegularRank_diagonal [Fintype I] [DecidableEq I] (u : I → A) :
    matrixRegularRank (Matrix.diagonal u) =
      ∑ i, Module.finrank Bit (LinearMap.mulLeft Bit (u i)).range := by
  unfold matrixRegularRank
  have h : matrixRegularAction (Matrix.diagonal u) =
      LinearMap.piMap (fun i => LinearMap.mulLeft Bit (u i)) := by
    apply LinearMap.ext
    intro x
    funext i
    exact Matrix.mulVec_diagonal u x i
  rw [h, finrank_range_piMap]

theorem matrixRegularKer_finrank_diagonal [Fintype I] [DecidableEq I] (u : I → A) :
    Module.finrank Bit (matrixRegularAction (Matrix.diagonal u)).ker =
      ∑ i, Module.finrank Bit (LinearMap.mulLeft Bit (u i)).ker := by
  have h := (matrixRegularAction (Matrix.diagonal u)).finrank_range_add_finrank_ker
  change matrixRegularRank (Matrix.diagonal u) + _ = Module.finrank Bit (I → A) at h
  rw [matrixRegularRank_diagonal, Module.finrank_pi_fintype] at h
  have hsum :
      (∑ i, Module.finrank Bit (LinearMap.mulLeft Bit (u i)).range) +
        (∑ i, Module.finrank Bit (LinearMap.mulLeft Bit (u i)).ker) = ∑ _ : I, Module.finrank Bit A := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => (LinearMap.mulLeft Bit (u i)).finrank_range_add_finrank_ker
  exact Nat.add_left_cancel (h.trans hsum.symm)

theorem matrixRegularRank_singleton (a : A) :
    matrixRegularRank (CongruenceSeed.MatrixPivot.singleton a) =
      Module.finrank Bit (LinearMap.mulLeft Bit a).range := by
  have h : CongruenceSeed.MatrixPivot.singleton a = Matrix.diagonal (fun _ : Unit => a) := by
    apply Matrix.ext
    rintro ⟨⟩ ⟨⟩
    simp [CongruenceSeed.MatrixPivot.singleton]
  rw [h, matrixRegularRank_diagonal, Fintype.sum_unique]

private theorem finrank_range_prodMap {U V : Type*} [AddCommGroup U] [AddCommGroup V]
    [Module Bit U] [Module Bit V] [Module.Finite Bit U] [Module.Finite Bit V]
    (f : Module.End Bit U) (g : Module.End Bit V) :
    Module.finrank Bit (f.prodMap g).range =
      Module.finrank Bit f.range + Module.finrank Bit g.range := by
  rw [LinearMap.range_prodMap]
  let e : (f.range.prod g.range : Submodule Bit (U × V)) ≃ₗ[Bit] f.range × g.range :=
    { toFun := fun x => (⟨x.val.1, x.property.1⟩, ⟨x.val.2, x.property.2⟩)
      invFun := fun x => ⟨(x.1.val, x.2.val), x.1.property, x.2.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  exact e.finrank_eq.trans Module.finrank_prod

theorem matrixRegularRank_fromBlocks_diagonal [Fintype I] [Fintype J]
    (M : Matrix I I A) (N : Matrix J J A) :
    matrixRegularRank (Matrix.fromBlocks M 0 0 N) = matrixRegularRank M + matrixRegularRank N := by
  let e := LinearEquiv.sumArrowLequivProdArrow I J Bit A
  have h : e.toLinearMap.comp ((matrixRegularAction (Matrix.fromBlocks M 0 0 N)).comp e.symm.toLinearMap) =
      (matrixRegularAction M).prodMap (matrixRegularAction N) := by
    apply LinearMap.ext
    intro x
    have hx : e.symm x = Sum.elim x.1 x.2 := rfl
    change e ((Matrix.fromBlocks M 0 0 N) *ᵥ e.symm x) = (M *ᵥ x.1, N *ᵥ x.2)
    rw [Matrix.fromBlocks_mulVec, hx]
    simp only [Matrix.zero_mulVec, add_zero, zero_add]
    rfl
  have he := finrank_range_equiv_comp (matrixRegularAction (Matrix.fromBlocks M 0 0 N)) e.symm e
  rw [h, finrank_range_prodMap] at he
  exact he.symm

end

end QLDPCEncoding
