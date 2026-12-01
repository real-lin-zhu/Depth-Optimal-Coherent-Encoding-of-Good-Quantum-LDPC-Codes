import QLDPCEncoding.LowRankMatrixCount

/-!
# Counting the restriction of a check matrix

Restricting a uniform check matrix to a fixed subspace gives a uniform
matrix on a basis of that subspace. A linear fibre decomposition gives
the exact count, which can then be combined with the rank count.
-/

namespace QLDPCEncoding

noncomputable section

private def linearFiberEquiv {E F : Type*} [AddCommGroup E] [AddCommGroup F]
    [Module Bit E] [Module Bit F] (f : E →ₗ[Bit] F) (hf : Function.Surjective f) :
    E ≃ F × f.ker := by
  let s := Function.surjInv hf
  have hs (y : F) : f (s y) = y := Function.surjInv_eq hf y
  refine
    { toFun := fun x => (f x, ⟨x - s (f x), by simp [LinearMap.mem_ker, map_sub, hs]⟩)
      invFun := fun p => p.2.1 + s p.1
      left_inv := fun x => sub_add_cancel x (s (f x))
      right_inv := ?_ }
  rintro ⟨y, k⟩
  have hy : f (k.1 + s y) = y := by
    rw [map_add, LinearMap.mem_ker.mp k.2, hs, zero_add]
  refine Prod.ext hy (Subtype.ext ?_)
  change k.1 + s y - s (f (k.1 + s y)) = k.1
  rw [hy, add_sub_cancel_right]

/-- Pulling an event back through a surjective linear map preserves its
uniform fraction. The equality uses integer counts. -/
theorem card_linear_pullback_mul {E F : Type*} [AddCommGroup E] [AddCommGroup F]
    [Module Bit E] [Module Bit F] [Finite E] [Finite F]
    (f : E →ₗ[Bit] F) (hf : Function.Surjective f) (p : F → Prop) :
    Nat.card {x : E // p (f x)} * Nat.card F = Nat.card {y : F // p y} * Nat.card E := by
  let e := linearFiberEquiv f hf
  let ep := e.subtypeEquiv (p := fun x => p (f x)) (q := fun y => p y.1) (fun _ => Iff.rfl)
  let et := Equiv.prodSubtypeFstEquivSubtypeProd (α := F) (β := f.ker) (p := p)
  rw [Nat.card_congr (ep.trans et), Nat.card_prod, Nat.card_congr e, Nat.card_prod]
  ac_rfl

variable {A B C K : Type*} [Fintype A] [Fintype B] [Fintype C] [Fintype K]

omit [Fintype A] [Fintype K] in
private def rightMultiply (U : Matrix B K Bit) : Matrix A B Bit →ₗ[Bit] Matrix A K Bit where
  toFun H := H * U
  map_add' H J := Matrix.add_mul H J U
  map_smul' c H := Matrix.smul_mul c H U

omit [Fintype A] in
private theorem surjective_rightMultiply (U : Matrix B K Bit)
    (hU : Function.Injective U.mulVecLin) : Function.Surjective (rightMultiply (A := A) U) := by
  classical
  let L := LinearMap.toMatrix' U.mulVecLin.leftInverse
  have hL : L.mulVecLin = U.mulVecLin.leftInverse := Matrix.toLin'_toMatrix' _
  have hLU : L * U = 1 := by
    apply Matrix.toLin'.injective
    change (L * U).mulVecLin = (1 : Matrix K K Bit).mulVecLin
    rw [Matrix.mulVecLin_mul, Matrix.mulVecLin_one, hL]
    apply LinearMap.ext
    intro x
    exact U.mulVecLin.leftInverse_apply_of_inj (LinearMap.ker_eq_bot.mpr hU) x
  intro M
  refine ⟨M * L, ?_⟩
  change M * L * U = M
  rw [Matrix.mul_assoc, hLU, Matrix.mul_one]

/-- Multiplication by a full-column-rank matrix preserves uniform
sampling on its range of possible outputs. -/
theorem card_rightMultiply_pullback_mul (U : Matrix B K Bit)
    (hU : Function.Injective U.mulVecLin) (p : Matrix A K Bit → Prop) :
    Nat.card {H : Matrix A B Bit // p (H * U)} * Nat.card (Matrix A K Bit) =
      Nat.card {J : Matrix A K Bit // p J} * Nat.card (Matrix A B Bit) :=
  card_linear_pullback_mul (rightMultiply U) (surjective_rightMultiply U hU) p

/-- A finite-dimensional subspace of binary words has a basis matrix
whose column space is precisely the subspace. -/
theorem exists_matrix_range_eq (S : Submodule Bit (Bits A)) :
    ∃ U : Matrix A (Fin (Module.finrank Bit S)) Bit,
      Function.Injective U.mulVecLin ∧ U.mulVecLin.range = S := by
  classical
  let b := (Module.finBasis Bit S).equivFun.symm
  let U := LinearMap.toMatrix' (S.subtype.comp b.toLinearMap)
  have hU : U.mulVecLin = S.subtype.comp b.toLinearMap := Matrix.toLin'_toMatrix' _
  refine ⟨U, ?_, ?_⟩
  · rw [hU]
    exact Subtype.val_injective.comp b.injective
  · rw [hU, LinearMap.range_comp, LinearMap.range_eq_top.mpr b.surjective, Submodule.map_top,
      Submodule.range_subtype]

/-- The rank of `H * X` only depends on the restriction of `H` to the
column space of `X`. -/
theorem card_mul_rank_le_exact (X : Matrix A B Bit) (k : ℕ) :
    Nat.card {H : Matrix C A Bit // (H * X).rank ≤ k} * 2 ^ (Fintype.card C * X.rank) =
      Nat.card {J : Matrix C (Fin X.rank) Bit // J.rank ≤ k} * Nat.card (Matrix C A Bit) := by
  classical
  obtain ⟨U, hinj, hU⟩ := exists_matrix_range_eq X.mulVecLin.range
  have hRank (H : Matrix C A Bit) : (H * X).rank = (H * U).rank := by
    change Module.finrank Bit (H * X).mulVecLin.range = Module.finrank Bit (H * U).mulVecLin.range
    rw [Matrix.mulVecLin_mul, Matrix.mulVecLin_mul, LinearMap.range_comp, LinearMap.range_comp, hU]
  let e : {H : Matrix C A Bit // (H * X).rank ≤ k} ≃ {H : Matrix C A Bit // (H * U).rank ≤ k} :=
    Equiv.subtypeEquivRight (fun H => by rw [hRank H])
  have hc := card_rightMultiply_pullback_mul (A := C) U hinj (fun J => J.rank ≤ k)
  rw [natCard_binaryMatrix, Fintype.card_fin] at hc
  exact (congrArg (· * 2 ^ (Fintype.card C * X.rank)) (Nat.card_congr e)).trans hc

/-- Uniform check matrices whose restriction to a fixed matrix has
rank at most `k` obey the same bound as matrices with `rank X` columns. -/
theorem card_mul_rank_le_bound (X : Matrix A B Bit) (k : ℕ) :
    Nat.card {H : Matrix C A Bit // (H * X).rank ≤ k} * 2 ^ (Fintype.card C * X.rank) ≤
      (∑ r : Fin (k + 1), X.rank.choose r.val *
        2 ^ (r.val * (Fintype.card C + X.rank - r.val))) * Nat.card (Matrix C A Bit) := by
  rw [card_mul_rank_le_exact]
  apply Nat.mul_le_mul_right
  simpa only [Fintype.card_fin] using
    card_binary_matrices_rank_le (A := C) (B := Fin X.rank) k

end

end QLDPCEncoding
