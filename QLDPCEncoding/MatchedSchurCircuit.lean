import QLDPCEncoding.SchurCoreCircuit

/-!
# Schur circuits for invertible sparse binary matrices

The support matching fixes an independent row permutation. The chosen
coordinates and their complement give the two block types. The final
wire permutation returns the solution in the original coordinates.
-/

namespace QLDPCEncoding

open Matrix QEC.Coding SparseXorCircuit
open scoped Classical

noncomputable section

variable {I : Type} [Fintype I] [DecidableEq I]

omit [DecidableEq I] in
private theorem weight_reindex_rows {M : Matrix I I Bit} {eta : ℕ} (hM : MatrixWeightBound M eta)
    (sigma : Equiv.Perm I) : MatrixWeightBound (M.submatrix sigma id) eta := by
  refine ⟨fun i => hM.1 (sigma i), fun j => ?_⟩
  have h : HammingWeight ((M.col j) ∘ sigma) = HammingWeight (M.col j) := by
    simp only [HammingWeight, hammingSupport, Finset.card_filter]
    exact Equiv.sum_comp sigma (fun i => if M i j ≠ 0 then 1 else 0)
  exact h.le.trans (hM.2 j)

private theorem bijective_reindex_mulVec {J : Type} [Fintype J] (M : Matrix I I Bit) (hM : IsUnit M)
    (rows cols : J ≃ I) : Function.Bijective (M.submatrix rows cols).mulVec := by
  have hPre : Function.Bijective (fun x : Bits J => x ∘ cols.symm) :=
    (Equiv.arrowCongr cols (Equiv.refl Bit)).bijective
  have hPost : Function.Bijective (fun x : Bits I => x ∘ rows) :=
    (Equiv.arrowCongr rows.symm (Equiv.refl Bit)).bijective
  have hMid : Function.Bijective M.mulVec := (M.toLinearEquiv' hM.invertible).bijective
  rw [funext (fun x => Matrix.submatrix_mulVec_equiv M x rows cols)]
  exact hPost.comp (hMid.comp hPre)

set_option maxHeartbeats 800000 in
/-- The matched Schur core has the stated contraction and sparsity
bounds, and its one-call circuit solves the original matrix equation. -/
theorem exists_matched_schur_core_circuit (M : Matrix I I Bit) (hM : IsUnit M)
    {eta : ℕ} (hη : 1 ≤ eta) (hWeight : MatrixWeightBound M eta) :
    ∃ (sigma : Equiv.Perm I) (chosen : Finset I),
      let rest := {i : I // i ∉ chosen}
      let _ : DecidableEq (↥chosen) := Classical.decEq _
      let _ : DecidableEq rest := Classical.decEq _
      let e := Equiv.sumCompl (fun i : I => i ∈ chosen)
      let rows := e.trans sigma
      let N := M.submatrix sigma id
      let F := N.submatrix (Subtype.val : chosen → I) (Subtype.val : rest → I)
      let G := N.submatrix (Subtype.val : rest → I) (Subtype.val : chosen → I)
      let D := N.submatrix (Subtype.val : rest → I) (Subtype.val : rest → I)
      let H := D + G * F
      (Fintype.card I) ⌈/⌉ (2 * eta - 1) ≤ chosen.card ∧ Fintype.card rest = Fintype.card I - chosen.card ∧
        M.submatrix rows e = Matrix.fromBlocks 1 F G D ∧
        MatrixWeightBound F (eta - 1) ∧ MatrixWeightBound G (eta - 1) ∧
        IsUnit H ∧ MatrixWeightBound H (eta + (eta - 1) ^ 2) ∧
        ∃ (solve : Bits rest ≃ₗ[Bit] Bits rest)
          (C : CoreCallCircuit (chosen ⊕ rest) chosen rest (Node (schurBefore G)) (Node (schurAfter F))),
          (∀ r, H.mulVec (solve r) = r) ∧
          C.extraSignals ≤ 32 * (Fintype.card I + Fintype.card (Entry F) + Fintype.card (Entry G)) ∧
          C.extraDepth ≤ 10 * Nat.clog 2 (eta + 1) ∧
          (∀ x : Bits (chosen ⊕ rest),
            let s := x ∘ Sum.inl
            let y := solve (x ∘ Sum.inr + G.mulVec s)
            C.run solve x = Sum.elim (s + F.mulVec y) y) ∧
          ∀ x : Bits I, M.mulVec (C.run solve (x ∘ rows) ∘ e.symm) = x := by
  obtain ⟨sigma, chosen, hDiag, hChosen, hIdentity⟩ :=
    exists_diagonal_identity_minor_of_sparse M hM eta hη hWeight.1 hWeight.2
  let rest := {i : I // i ∉ chosen}
  let : DecidableEq (↥chosen) := Classical.decEq _
  let : DecidableEq rest := Classical.decEq _
  let e := Equiv.sumCompl (fun i : I => i ∈ chosen)
  let rows := e.trans sigma
  let N := M.submatrix sigma id
  let F := N.submatrix (Subtype.val : chosen → I) (Subtype.val : rest → I)
  let G := N.submatrix (Subtype.val : rest → I) (Subtype.val : chosen → I)
  let D := N.submatrix (Subtype.val : rest → I) (Subtype.val : rest → I)
  have hBlock : M.submatrix rows e = Matrix.fromBlocks 1 F G D := by
    apply Matrix.ext
    rintro (i | i) (j | j)
    · have h := congrArg (fun A : Matrix chosen chosen Bit => A i j) hIdentity
      change M (sigma i.val) j.val = (1 : Matrix chosen chosen Bit) i j
      by_cases he : i = j
      · simpa only [Matrix.one_apply, Matrix.submatrix_apply, if_pos he] using h
      · simpa only [Matrix.one_apply, Matrix.submatrix_apply, if_neg he] using h
    · rfl
    · rfl
    · rfl
  have hCard : Fintype.card (chosen ⊕ rest) = Fintype.card I := Fintype.card_congr e
  have hRest : Fintype.card rest = Fintype.card I - chosen.card := by
    rw [Fintype.card_sum, Fintype.card_coe] at hCard
    omega
  have hN : MatrixWeightBound N eta := weight_reindex_rows hWeight sigma
  obtain ⟨hF, hG, _⟩ := schur_core_weight_bound hN (fun i => (hDiag i).trans_ne one_ne_zero) chosen
  have hD : MatrixWeightBound D eta := hN.submatrix (Function.Embedding.subtype _) (Function.Embedding.subtype _)
  have hUnitBlock := bijective_reindex_mulVec M hM rows e
  rw [hBlock] at hUnitBlock
  obtain ⟨hUnit, hCore, solve, C, hSolve, hSize, hDepth, hRun, hCorrect⟩ :=
    schur_core_circuit_of_blocks F G D hUnitBlock hη hF hG hD
  refine ⟨sigma, chosen, hChosen, hRest, hBlock, hF, hG, hUnit, hCore, solve, C, hSolve, ?_, hDepth, hRun, ?_⟩
  · have h : C.extraSignals ≤ 32 * (Fintype.card (chosen ⊕ rest) + Fintype.card (Entry F) + Fintype.card (Entry G)) := hSize
    rw [hCard] at h
    exact h
  · intro x
    have hx := hCorrect (x ∘ rows)
    rw [← hBlock, Matrix.submatrix_mulVec_equiv] at hx
    funext j
    simpa only [Function.comp_apply, Equiv.apply_symm_apply] using congrFun hx (rows.symm j)

/-- An invertible weight-one binary matrix is inverted by a relabeling. -/
theorem sparse_weight_one_inverse_permutation (M : Matrix I I Bit) (hM : IsUnit M)
    (hWeight : MatrixWeightBound M 1) : ∃ sigma : Equiv.Perm I, ∀ x : Bits I, M.mulVec (x ∘ sigma) = x := by
  obtain ⟨sigma, hDiag⟩ := exists_support_diagonal M hM
  let N := M.submatrix sigma id
  have hNW : MatrixWeightBound N 1 := weight_reindex_rows hWeight sigma
  have hN : N = 1 := by
    apply Matrix.ext
    intro i j
    rw [Matrix.one_apply]
    by_cases he : i = j
    · subst j
      rw [if_pos rfl]
      exact hDiag i
    · rw [if_neg he]
      by_contra hj
      have hi : i ∈ hammingSupport (N.row i) := by
        simp only [hammingSupport, Finset.mem_filter, Finset.mem_univ, true_and]
        exact (hDiag i).trans_ne one_ne_zero
      have hj' : j ∈ hammingSupport (N.row i) := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩
      exact he (Finset.card_le_one.mp (hNW.1 i) i hi j hj')
  refine ⟨sigma, fun x => ?_⟩
  have h := Matrix.submatrix_mulVec_equiv M (x ∘ sigma) sigma (Equiv.refl I)
  change N.mulVec (x ∘ sigma) = (M.mulVec (x ∘ sigma)) ∘ sigma at h
  rw [hN, Matrix.one_mulVec] at h
  funext j
  simpa only [Function.comp_apply, Equiv.apply_symm_apply] using (congrFun h (sigma.symm j)).symm

end

end QLDPCEncoding
