import QLDPCEncoding.PairedLocalChoice
import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# Row and kernel codes of full-rank random checks

A full-row-rank check is specified by its row space and a linear
isomorphism from the row-coordinate space to that subspace. Each row
space has the same number of such isomorphisms. Lean-QECert identifies
the kernel code with the dual of the row code.
-/

namespace QLDPCEncoding

open QEC.Coding

noncomputable section

variable {A C : Type} [Fintype A] [Fintype C]

/-- Check matrices conditioned on full row rank. -/
abbrev FullRowRankMatrix (C A : Type) [Fintype A] :=
  {M : Matrix C A Bit // Function.Surjective M.mulVec}

/-- Subspaces of binary words of a specified dimension. -/
abbrev LocalCodeSpace (A : Type) [Fintype A] (r : ℕ) :=
  {S : Submodule Bit (Bits A) // Module.finrank Bit S = r}

/-- Lean-QECert's word transpose agrees with the actual matrix transpose. -/
theorem wordLinearMapTranspose_mulVecLin (M : Matrix C A Bit) :
    wordLinearMapTranspose M.mulVecLin = M.transpose.mulVecLin := by
  classical
  apply LinearMap.ext
  intro y
  funext i
  change (∑ k : C, y k * M.mulVecLin (Pi.single i 1) k) = ∑ k : C, M k i * y k
  have h : M.mulVecLin (Pi.single i 1) = M.col i := Matrix.mulVec_single_one M i
  simp only [h, Matrix.col_apply, mul_comm]

private theorem fullRowRank_iff_transpose_injective (M : Matrix C A Bit) :
    Function.Surjective M.mulVec ↔ Function.Injective M.transpose.mulVecLin := by
  constructor
  · intro hm
    have hM : Module.finrank Bit M.mulVecLin.range = Module.finrank Bit (Bits C) := by
      rw [LinearMap.range_eq_top.mpr hm]
      simp
    have hT : Module.finrank Bit M.transpose.mulVecLin.range = Module.finrank Bit (Bits C) :=
      (Matrix.rank_transpose M).trans hM
    have h := M.transpose.mulVecLin.finrank_range_add_finrank_ker
    rw [hT] at h
    have hK : Module.finrank Bit M.transpose.mulVecLin.ker = 0 :=
      Nat.add_left_cancel (h.trans (Nat.add_zero _).symm)
    exact LinearMap.ker_eq_bot.mp (Submodule.finrank_eq_zero.mp hK)
  · intro hm
    have hM : Module.finrank Bit M.mulVecLin.range = Module.finrank Bit (Bits C) :=
      (Matrix.rank_transpose M).symm.trans (LinearMap.finrank_range_of_inj hm)
    exact LinearMap.range_eq_top.mp (Submodule.eq_top_of_finrank_eq hM)

/-- The row subspace of a full-rank check has dimension equal to its
number of rows. -/
def fullRankRowSpace (M : FullRowRankMatrix C A) : LocalCodeSpace A (Fintype.card C) :=
  ⟨M.1.transpose.mulVecLin.range, by
    rw [LinearMap.finrank_range_of_inj ((fullRowRank_iff_transpose_injective M.1).mp M.2)]
    simp⟩

theorem fullRankRowSpace_eq_rowCode (M : FullRowRankMatrix C A) :
    (⟨(fullRankRowSpace M).1⟩ : LinearCode Bit A) = parityCheckRowCode M.1.mulVecLin := by
  change (⟨M.1.transpose.mulVecLin.range⟩ : LinearCode Bit A) = ⟨(wordLinearMapTranspose M.1.mulVecLin).range⟩
  rw [wordLinearMapTranspose_mulVecLin]

private def rowBasisEquiv (S : LocalCodeSpace A (Fintype.card C)) :
    {M : FullRowRankMatrix C A // fullRankRowSpace M = S} ≃ (Bits C ≃ₗ[Bit] S.1) := by
  classical
  let fibre := {M : FullRowRankMatrix C A // fullRankRowSpace M = S}
  let encode (M : fibre) : Bits C ≃ₗ[Bit] S.1 :=
    (LinearEquiv.ofInjective _ ((fullRowRank_iff_transpose_injective M.1.1).mp M.1.2)).trans
      (LinearEquiv.ofEq _ _ (congrArg Subtype.val M.2))
  have hencode (M : fibre) (x : Bits C) : (encode M x).1 = M.1.1.transpose.mulVecLin x := by
    rfl
  let decode (b : Bits C ≃ₗ[Bit] S.1) : Matrix C A Bit :=
    (LinearMap.toMatrix' (S.1.subtype.comp b.toLinearMap)).transpose
  have hdecode (b : Bits C ≃ₗ[Bit] S.1) : (decode b).transpose.mulVecLin = S.1.subtype.comp b.toLinearMap := by
    rw [show (decode b).transpose = LinearMap.toMatrix' (S.1.subtype.comp b.toLinearMap) from
      Matrix.transpose_transpose _]
    exact Matrix.toLin'_toMatrix' _
  have hfull (b : Bits C ≃ₗ[Bit] S.1) : Function.Surjective (decode b).mulVec := by
    apply (fullRowRank_iff_transpose_injective _).mpr
    rw [hdecode]
    exact Subtype.val_injective.comp b.injective
  have hspace (b : Bits C ≃ₗ[Bit] S.1) : fullRankRowSpace ⟨decode b, hfull b⟩ = S := by
    apply Subtype.ext
    change (decode b).transpose.mulVecLin.range = S.1
    rw [hdecode, LinearMap.range_comp, LinearMap.range_eq_top.mpr b.surjective, Submodule.map_top,
      Submodule.range_subtype]
  refine
    { toFun := encode
      invFun := fun b => ⟨⟨decode b, hfull b⟩, hspace b⟩
      left_inv := ?_
      right_inv := ?_ }
  · intro M
    apply Subtype.ext
    apply Subtype.ext
    apply Matrix.transpose_injective
    apply Matrix.toLin'.injective
    change (decode (encode M)).transpose.mulVecLin = M.1.1.transpose.mulVecLin
    rw [hdecode]
    apply LinearMap.ext
    intro x
    exact hencode M x
  · intro b
    apply LinearEquiv.ext
    intro x
    apply Subtype.ext
    change (encode ⟨⟨decode b, hfull b⟩, hspace b⟩ x).1 = (b x).1
    rw [hencode]
    change (decode b).transpose.mulVecLin x = (b x).1
    rw [hdecode]
    rfl

/-- The full-rank sampling space is a product of the row subspace
and its choice of basis, with a common second factor. -/
def fullRankRowSpaceEquiv (C A : Type) [Fintype C] [Fintype A] :
    FullRowRankMatrix C A ≃ LocalCodeSpace A (Fintype.card C) × (Bits C ≃ₗ[Bit] Bits C) := by
  let basis (S : LocalCodeSpace A (Fintype.card C)) : Bits C ≃ₗ[Bit] S.1 :=
    LinearEquiv.ofFinrankEq _ _ (by simpa [Bits] using S.2.symm)
  let rebase (S : LocalCodeSpace A (Fintype.card C)) :
      (Bits C ≃ₗ[Bit] S.1) ≃ (Bits C ≃ₗ[Bit] Bits C) :=
    { toFun := fun b => b.trans (basis S).symm
      invFun := fun b => b.trans (basis S)
      left_inv := fun b => by ext x; simp
      right_inv := fun b => by ext x; simp }
  exact (Equiv.sigmaFiberEquiv (fullRankRowSpace (A := A) (C := C))).symm.trans
    (Equiv.sigmaEquivProdOfEquiv fun S => (rowBasisEquiv S).trans (rebase S))

@[simp] theorem fullRankRowSpaceEquiv_fst (M : FullRowRankMatrix C A) :
    (fullRankRowSpaceEquiv C A M).1 = fullRankRowSpace M := rfl

private def moveBasisFactor {U S T : Type} (e : U ≃ S × T) (V : Type) : U × V ≃ (S × V) × T where
  toFun p := (((e p.1).1, p.2), (e p.1).2)
  invFun p := (e.symm (p.1.1, p.2), p.1.2)
  left_inv p := by rcases p with ⟨u, v⟩; simp
  right_inv p := by rcases p with ⟨⟨s, v⟩, t⟩; simp

/-- A full-rank row code is uniformly distributed on the subspaces of
its dimension, also when paired with a separate uniform sample. -/
theorem finiteUniformMass_fullRank_row_product (V : Type) (event : LinearCode Bit A → V → Prop) :
    finiteUniformMass (FullRowRankMatrix C A × V) (fun p => event (parityCheckRowCode p.1.1.mulVecLin) p.2) =
      finiteUniformMass (LocalCodeSpace A (Fintype.card C) × V) (fun p => event ⟨p.1.1⟩ p.2) := by
  let Basis := Bits C ≃ₗ[Bit] Bits C
  let Space := LocalCodeSpace A (Fintype.card C)
  have : Finite Basis := Finite.of_injective (fun e : Basis => (e : Bits C → Bits C)) DFunLike.coe_injective
  have : Nonempty Basis := ⟨LinearEquiv.refl _ _⟩
  calc
    _ = finiteUniformMass ((Space × V) × Basis) (fun p => event ⟨p.1.1.1⟩ p.1.2) := by
      simpa only [moveBasisFactor, fullRankRowSpaceEquiv_fst, fullRankRowSpace_eq_rowCode, Equiv.coe_fn_mk] using
        finiteUniformMass_equiv (moveBasisFactor (fullRankRowSpaceEquiv C A) V)
          (fun p => event ⟨p.1.1.1⟩ p.1.2)
    _ = _ := finiteUniformMass_fst (fun p : Space × V => event ⟨p.1.1⟩ p.2)

private theorem dual_space_dimension (r s : ℕ) (h : r + s = Fintype.card A) (S : LocalCodeSpace A r) :
    Module.finrank Bit (LinearCode.mk S.1).dual.carrier = s := by
  have hd := LinearCode.dimension_add_dual_dimension_eq_length (LinearCode.mk S.1)
  rw [Dimension_eq_finrank_carrier, Dimension_eq_finrank_carrier] at hd
  change Module.finrank Bit S.1 + Module.finrank Bit (LinearCode.mk S.1).dual.carrier = Fintype.card A at hd
  rw [S.2] at hd
  omega

private def dualSpaceEquiv (r s : ℕ) (h : r + s = Fintype.card A) : LocalCodeSpace A r ≃ LocalCodeSpace A s where
  toFun S := ⟨(LinearCode.mk S.1).dual.carrier, dual_space_dimension r s h S⟩
  invFun S := ⟨(LinearCode.mk S.1).dual.carrier, dual_space_dimension s r ((Nat.add_comm _ _).trans h) S⟩
  left_inv S := Subtype.ext (LinearCode.dual_dual_carrier_eq ⟨S.1⟩)
  right_inv S := Subtype.ext (LinearCode.dual_dual_carrier_eq ⟨S.1⟩)

/-- The row code of one full-rank matrix has the same distribution as
the kernel of a full-rank matrix with the complementary row count. -/
theorem finiteUniformMass_fullRank_row_product_eq_kernel_product {D : Type} [Fintype D]
    (hd : Fintype.card C + Fintype.card D = Fintype.card A)
    (V : Type) (event : LinearCode Bit A → V → Prop) :
    finiteUniformMass (FullRowRankMatrix C A × V) (fun p => event (parityCheckRowCode p.1.1.mulVecLin) p.2) =
      finiteUniformMass (FullRowRankMatrix D A × V) (fun p => event (parityCheckKernelCode p.1.1.mulVecLin) p.2) := by
  let e := dualSpaceEquiv (A := A) (Fintype.card D) (Fintype.card C) ((Nat.add_comm _ _).trans hd)
  rw [finiteUniformMass_fullRank_row_product]
  have hr := finiteUniformMass_fullRank_row_product (C := D) V (fun U v => event U.dual v)
  simp only [parityCheckRowCode_dual_eq_kernelCode] at hr
  rw [hr]
  symm
  exact finiteUniformMass_equiv (e.prodCongr (Equiv.refl V)) (fun p => event ⟨p.1.1⟩ p.2)

end

end QLDPCEncoding
