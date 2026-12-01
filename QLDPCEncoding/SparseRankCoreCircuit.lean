import QLDPCEncoding.CoreCallCircuit
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# Rank-core reduction with its sparse XOR interfaces

The selected minor is used in the proof of invertibility. The circuit
loads the selected rows, solves the smaller equation, and adds the
selected-column image to the carried input.
-/

namespace QLDPCEncoding

open Matrix QEC.Coding SparseXorCircuit
open scoped Classical

noncomputable section

variable {I T : Type} [Fintype I] [Fintype T]

theorem isUnit_matrix_of_mulVecLinearEquiv (M : Matrix I I Bit) (L : Bits I ≃ₗ[Bit] Bits I)
    (hL : ∀ x, L x = M.mulVec x) : IsUnit M := by
  apply Matrix.isUnit_toLin'_iff.mp
  exact ⟨LinearMap.GeneralLinearGroup.ofLinearEquiv L, LinearMap.ext hL⟩

private theorem range_selected_columns_le (K : Matrix I I Bit) (cols : T ↪ I) :
    LinearMap.range (K.submatrix id cols).mulVecLin ≤ LinearMap.range K.mulVecLin := by
  rw [Matrix.range_mulVecLin, Matrix.range_mulVecLin]
  apply Submodule.span_mono
  rintro _ ⟨j, rfl⟩
  exact ⟨cols j, rfl⟩

private theorem weight_pos_of_rank_pos {K : Matrix I I Bit} {eta : ℕ}
    (hK : MatrixWeightBound K eta) (hrank : 0 < K.rank) : 0 < eta := by
  by_contra! h
  have hZero : K = 0 := by
    apply Matrix.ext
    intro i j
    have hz : HammingWeight (K.row i) = 0 := Nat.eq_zero_of_le_zero ((hK.1 i).trans h)
    exact congrFun ((HammingWeight_eq_zero_iff _).mp hz) j
  simp [hZero] at hrank

/-- A full-rank invertible minor gives a literal smaller binary core and
a one-call circuit for the inverse, with both interface resource bounds. -/
theorem sparse_rank_core_circuit (K : Matrix I I Bit) (hM : IsUnit (1 + K))
    (rows cols : T ↪ I) (hrank : 0 < K.rank) (hT : K.rank = Fintype.card T)
    (hminor : IsUnit (K.submatrix rows cols)) {eta : ℕ} (hK : MatrixWeightBound K eta) :
    let U := K.submatrix id cols
    let V := K.submatrix rows id
    let H := K.submatrix rows cols + V * U
    IsUnit H ∧ MatrixWeightBound U eta ∧ MatrixWeightBound V eta ∧ MatrixWeightBound H (eta + eta ^ 2) ∧
      ∃ (solve : Bits T ≃ₗ[Bit] Bits T)
        (C : CoreCallCircuit I I T (Node (Matrix.fromRows (1 : Matrix I I Bit) V))
          (Node (Matrix.fromCols (1 : Matrix I I Bit) U))),
        (∀ y, H.mulVec (solve y) = y) ∧
        C.extraSignals ≤ 40 * Fintype.card I * (1 + eta) ∧ C.extraDepth ≤ 10 * Nat.clog 2 (eta + 1) ∧
        (∀ x, C.run solve x = x + U.mulVec (solve (V.mulVec x))) ∧
        ∀ x, (1 + K).mulVec (C.run solve x) = x := by
  let U := K.submatrix id cols
  let V := K.submatrix rows id
  let B := K.submatrix rows cols
  let H := B + V * U
  let original := (1 + K).toLinearEquiv' hM.invertible
  let minor := B.toLinearEquiv' hminor.invertible
  let restrict : Bits I →ₗ[Bit] Bits T := LinearMap.pi (fun j => LinearMap.proj (rows j))
  have hOriginal (x) : original x = x + K.mulVecLin x := by
    change (1 + K).mulVec x = x + K.mulVec x
    rw [Matrix.add_mulVec, Matrix.one_mulVec]
  have hMinor (y) : minor y = restrict (U.mulVecLin y) := rfl
  have hRankMap : Module.finrank Bit (LinearMap.range K.mulVecLin) = Module.finrank Bit (Bits T) := by
    rw [Module.finrank_fintype_fun_eq_card]
    exact hT
  obtain ⟨P, hP, hInverse⟩ := sparse_core_of_minor original K.mulVecLin U.mulVecLin restrict minor
    hOriginal hMinor (range_selected_columns_le K cols) hRankMap
  have hCore (y) : P y = H.mulVec y := by
    have h := hP y
    change P y = B.mulVec y + V.mulVec (U.mulVec y) at h
    simpa only [H, Matrix.add_mulVec, Matrix.mulVec_mulVec] using h
  obtain ⟨hU, hV, hH⟩ := sparse_core_weight_bound hK rows cols
  let before := Matrix.fromRows (1 : Matrix I I Bit) V
  let after := Matrix.fromCols (1 : Matrix I I Bit) U
  have hBefore : MatrixWeightBound before (1 + eta) := MatrixWeightBound.one.fromRows hV
  have hAfter : MatrixWeightBound after (1 + eta) := MatrixWeightBound.one.fromCols hU
  let C := CoreCallCircuit.ofMatrices before after hBefore hAfter
  have hWeight : 0 < eta := weight_pos_of_rank_pos hK hrank
  have hSize : C.extraSignals ≤ 40 * Fintype.card I * (1 + eta) := by
    let q := Fintype.card I
    have hTq : Fintype.card T ≤ q := Fintype.card_le_of_injective cols cols.injective
    have hVq : Fintype.card (Entry V) ≤ q * eta :=
      (card_entries_le V hV).trans (Nat.mul_le_mul_right eta hTq)
    have hUq : Fintype.card (Entry U) ≤ q * eta := card_entries_le U hU
    have hBound := CoreCallCircuit.extraSignals_ofMatrices_le before after hBefore hAfter
    simp only [before, after, card_entries_fromRows, card_entries_fromCols, card_entries_one] at hBound
    refine hBound.trans ?_
    change 8 * (q + q + Fintype.card T + (q + Fintype.card (Entry V)) + (q + Fintype.card (Entry U))) ≤
      40 * q * (1 + eta)
    rw [show 40 * q * (1 + eta) = 40 * q + 40 * (q * eta) by ring]
    omega
  have hDepth : C.extraDepth ≤ 10 * Nat.clog 2 (eta + 1) :=
    CoreCallCircuit.extraDepth_ofMatrices_le_log before after hBefore hAfter hWeight (by omega) (by omega)
  have hRun (x : Bits I) : C.run P.symm x = x + U.mulVec (P.symm (V.mulVec x)) := by
    simp only [C, CoreCallCircuit.run_ofMatrices, before, after, Matrix.fromRows_mulVec, Matrix.fromCols_mulVec_sumElim,
      Matrix.one_mulVec, Function.comp_def, Sum.elim_inl, Sum.elim_inr]
  refine ⟨isUnit_matrix_of_mulVecLinearEquiv H P hCore, hU, hV, hH, P.symm, C, ?_, hSize, hDepth, hRun, ?_⟩
  · intro y
    rw [← hCore, P.apply_symm_apply]
  · intro x
    have hInv := hInverse x
    change original.symm x = x + U.mulVec (P.symm (V.mulVec x)) at hInv
    rw [hRun, ← hInv]
    exact original.apply_symm_apply x

/-- The zero residual needs only the original input wires. -/
theorem zero_rank_core_run (x : Bits I) : ((1 : Matrix I I Bit) + 0).mulVec x = x := by
  rw [add_zero, Matrix.one_mulVec]

end

end QLDPCEncoding
