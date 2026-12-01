import QLDPCEncoding.SparseRankCoreCircuit
import Mathlib.Data.Matrix.Block

/-!
# Matched-coordinate elimination with sparse XOR interfaces

The input carries its selected coordinates through the solve. The two
stages compute the lower and upper block shears using only sparse
matrix circuits.
-/

namespace QLDPCEncoding

open Matrix QEC.Coding SparseXorCircuit
open scoped Classical

noncomputable section

variable {S T : Type} [Fintype S] [Fintype T]

def schurBefore (G : Matrix T S Bit) : Matrix (S ⊕ T) (S ⊕ T) Bit := Matrix.fromBlocks 1 0 G 1

def schurAfter (F : Matrix S T Bit) : Matrix (S ⊕ T) (S ⊕ T) Bit := Matrix.fromBlocks 1 F 0 1

private theorem before_mulVec (G : Matrix T S Bit) (x : Bits (S ⊕ T)) :
    (schurBefore G).mulVec x = Sum.elim (x ∘ Sum.inl) (x ∘ Sum.inr + G.mulVec (x ∘ Sum.inl)) := by
  rw [schurBefore, Matrix.fromBlocks_mulVec]
  simp only [Matrix.one_mulVec, Matrix.zero_mulVec, add_zero, add_comm]

private theorem after_mulVec (F : Matrix S T Bit) (w : Bits S) (y : Bits T) :
    (schurAfter F).mulVec (Sum.elim w y) = Sum.elim (w + F.mulVec y) y := by
  rw [schurAfter, Matrix.fromBlocks_mulVec]
  simp only [Function.comp_def, Sum.elim_inl, Sum.elim_inr, Matrix.one_mulVec, Matrix.zero_mulVec, zero_add]

private theorem entry_count_before (G : Matrix T S Bit) :
    Fintype.card (Entry (schurBefore G)) = Fintype.card (S ⊕ T) + Fintype.card (Entry G) := by
  change Fintype.card (Entry (Matrix.fromRows (Matrix.fromCols (1 : Matrix S S Bit) (0 : Matrix S T Bit))
    (Matrix.fromCols G (1 : Matrix T T Bit)))) = _
  simp only [card_entries_fromRows, card_entries_fromCols, card_entries_one, card_entries_zero, Fintype.card_sum]
  omega

private theorem entry_count_after (F : Matrix S T Bit) :
    Fintype.card (Entry (schurAfter F)) = Fintype.card (S ⊕ T) + Fintype.card (Entry F) := by
  change Fintype.card (Entry (Matrix.fromRows (Matrix.fromCols (1 : Matrix S S Bit) F)
    (Matrix.fromCols (0 : Matrix T S Bit) (1 : Matrix T T Bit)))) = _
  simp only [card_entries_fromRows, card_entries_fromCols, card_entries_one, card_entries_zero, Fintype.card_sum]
  omega

private theorem weight_schurBefore {G : Matrix T S Bit} {eta : ℕ} (hη : 1 ≤ eta)
    (hG : MatrixWeightBound G (eta - 1)) : MatrixWeightBound (schurBefore G) (eta + 1) := by
  have h := (MatrixWeightBound.one.fromCols (MatrixWeightBound.zero (I := T) (J := S))).fromRows
    (hG.fromCols MatrixWeightBound.one)
  rw [show (1 + 0) + (eta - 1 + 1) = eta + 1 by omega] at h
  exact h

private theorem weight_schurAfter {F : Matrix S T Bit} {eta : ℕ} (hη : 1 ≤ eta)
    (hF : MatrixWeightBound F (eta - 1)) : MatrixWeightBound (schurAfter F) (eta + 1) := by
  have h := (MatrixWeightBound.one.fromCols hF).fromRows
    ((MatrixWeightBound.zero (I := S) (J := T)).fromCols MatrixWeightBound.one)
  rw [show (1 + (eta - 1)) + (0 + 1) = eta + 1 by omega] at h
  exact h

private theorem identityBlock_mulVec (F : Matrix S T Bit) (G : Matrix T S Bit) (D : Matrix T T Bit)
    (s : Bits S) (t : Bits T) :
    (Matrix.fromBlocks 1 F G D).mulVec (Sum.elim s t) =
      Sum.elim (s + F.mulVec t) (G.mulVec s + D.mulVec t) := by
  rw [Matrix.fromBlocks_mulVec]
  simp only [Function.comp_def, Sum.elim_inl, Sum.elim_inr, Matrix.one_mulVec]

/-- Given the matched identity block, one call to its Schur core solves
the block equation with linear interface size and logarithmic depth in
the spread of the sparse interfaces. -/
theorem schur_core_circuit_of_blocks (F : Matrix S T Bit) (G : Matrix T S Bit) (D : Matrix T T Bit)
    (hM : Function.Bijective (Matrix.fromBlocks 1 F G D).mulVec) {eta : ℕ} (hη : 1 ≤ eta)
    (hF : MatrixWeightBound F (eta - 1)) (hG : MatrixWeightBound G (eta - 1)) (hD : MatrixWeightBound D eta) :
    let H := D + G * F
    IsUnit H ∧ MatrixWeightBound H (eta + (eta - 1) ^ 2) ∧
      ∃ (solve : Bits T ≃ₗ[Bit] Bits T)
        (C : CoreCallCircuit (S ⊕ T) S T (Node (schurBefore G)) (Node (schurAfter F))),
        (∀ r, H.mulVec (solve r) = r) ∧
        C.extraSignals ≤ 32 * (Fintype.card (S ⊕ T) + Fintype.card (Entry F) + Fintype.card (Entry G)) ∧
        C.extraDepth ≤ 10 * Nat.clog 2 (eta + 1) ∧
        (∀ x : Bits (S ⊕ T),
          let s := x ∘ Sum.inl
          let y := solve (x ∘ Sum.inr + G.mulVec s)
          C.run solve x = Sum.elim (s + F.mulVec y) y) ∧
        ∀ x, (Matrix.fromBlocks 1 F G D).mulVec (C.run solve x) = x := by
  let H := D + G * F
  let combine : (Bits S × Bits T) ≃ Bits (S ⊕ T) := (Equiv.sumArrowEquivProdArrow S T Bit).symm
  have hChange : (blockWithIdentity F.mulVecLin G.mulVecLin D.mulVecLin : (Bits S × Bits T) → (Bits S × Bits T)) =
      combine.symm ∘ (Matrix.fromBlocks 1 F G D).mulVec ∘ combine := by
    funext ⟨s, t⟩
    change (_, _) = combine.symm ((Matrix.fromBlocks 1 F G D).mulVec (Sum.elim s t))
    rw [identityBlock_mulVec]
    rfl
  have hBlock : Function.Bijective (blockWithIdentity F.mulVecLin G.mulVecLin D.mulVecLin) := by
    rw [hChange]
    exact combine.symm.bijective.comp (hM.comp combine.bijective)
  let E := LinearEquiv.ofBijective (schurCore F.mulVecLin G.mulVecLin D.mulVecLin)
    (schurCore_bijective F.mulVecLin G.mulVecLin D.mulVecLin hBlock)
  have hCore (r) : E r = H.mulVec r := by
    change D.mulVec r + G.mulVec (F.mulVec r) = (D + G * F).mulVec r
    rw [Matrix.add_mulVec, Matrix.mulVec_mulVec]
  let before := schurBefore G
  let after := schurAfter F
  have hBefore : MatrixWeightBound before (eta + 1) := weight_schurBefore hη hG
  have hAfter : MatrixWeightBound after (eta + 1) := weight_schurAfter hη hF
  let C := CoreCallCircuit.ofMatrices before after hBefore hAfter
  have hSize : C.extraSignals ≤ 32 * (Fintype.card (S ⊕ T) + Fintype.card (Entry F) + Fintype.card (Entry G)) := by
    have h := CoreCallCircuit.extraSignals_ofMatrices_le before after hBefore hAfter
    simp only [before, after, entry_count_before, entry_count_after] at h
    exact h.trans (by simp only [Fintype.card_sum]; omega)
  have hDepth : C.extraDepth ≤ 10 * Nat.clog 2 (eta + 1) :=
    CoreCallCircuit.extraDepth_ofMatrices_le_log before after hBefore hAfter hη le_rfl le_rfl
  have hRun (x : Bits (S ⊕ T)) :
      let s := x ∘ Sum.inl
      let y := E.symm (x ∘ Sum.inr + G.mulVec s)
      C.run E.symm x = Sum.elim (s + F.mulVec y) y := by
    dsimp only [C, before, after]
    rw [CoreCallCircuit.run_ofMatrices, before_mulVec, after_mulVec]
    rfl
  refine ⟨isUnit_matrix_of_mulVecLinearEquiv H E hCore, ?_, E.symm, C, ?_, hSize, hDepth, hRun, ?_⟩
  · rw [pow_two]
    exact hD.add (hG.mul hF)
  · intro r
    rw [← hCore, E.apply_symm_apply]
  · intro x
    let s := x ∘ Sum.inl
    let t := x ∘ Sum.inr
    let y := E.symm (t + G.mulVec s)
    have hSolve := schur_solve F.mulVecLin G.mulVecLin D.mulVecLin E (fun _ => rfl) (s, t)
    change (s + F.mulVec y + F.mulVec y, G.mulVec (s + F.mulVec y) + D.mulVec y) = (s, t) at hSolve
    have hS : s + F.mulVec y + F.mulVec y = s := congrArg Prod.fst hSolve
    have hT : G.mulVec (s + F.mulVec y) + D.mulVec y = t := congrArg Prod.snd hSolve
    have hForm : C.run E.symm x = Sum.elim (s + F.mulVec y) y := hRun x
    rw [hForm, identityBlock_mulVec, hS, hT]
    funext p
    cases p <;> rfl

end

end QLDPCEncoding
