import QLDPCEncoding.ProductExpansionCovers
import QLDPCEncoding.ProductKernelRectangle
import QEC.Coding.CSS.ParityChecks

/-!
# The deterministic small-weight product-expansion argument

Delete the heavy rows and columns. The light rectangle vanishes by
the rank and sparse intersection bounds. The deleted lines then form
a support cover small enough for Lean-QECert's supported decomposition.
-/

namespace QLDPCEncoding.Tanner

open QEC.Coding QEC.Coding.QuantumTanner

noncomputable section

variable {A B C D : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D]

/-- The word obtained by indexing matrix entries by coordinate pairs. -/
def matrixWord (X : Matrix A B Bit) : Bits (A × B) := fun p => X p.1 p.2

private def wordMatrix (x : Bits (A × B)) : Matrix A B Bit := Matrix.of fun i j => x (i, j)

/-- Membership in the row and column sum implies that both local
checks together annihilate the matrix. -/
private theorem matrix_productKernel_of_mem_dualTensorCode (P : Matrix C A Bit) (Q : Matrix D B Bit)
    (x : Bits (A × B))
    (hx : x ∈ (dualTensorCode (parityCheckKernelCode P.mulVecLin)
      (parityCheckKernelCode Q.mulVecLin)).carrier) :
    P * wordMatrix x * Q.transpose = 0 := by
  have hx' : x ∈ (columnCode (B := B) (parityCheckKernelCode P.mulVecLin)).carrier ⊔
      (rowCode (A := A) (parityCheckKernelCode Q.mulVecLin)).carrier := hx
  obtain ⟨c, hc, r, hr, heq⟩ := Submodule.mem_sup.mp hx'
  have hX : wordMatrix x = wordMatrix c + wordMatrix r := by
    apply Matrix.ext
    intro i j
    exact (congrFun heq (i, j)).symm
  have hC : P * wordMatrix c = 0 := by
    apply Matrix.ext
    intro i j
    have hcj : P.mulVecLin (columnRestriction j c) = 0 := hc j
    exact congrFun hcj i
  have hR : wordMatrix r * Q.transpose = 0 := by
    apply Matrix.ext
    intro i j
    have hri : Q.mulVecLin (rowRestriction i r) = 0 := hr i
    change (∑ k : B, r (i, k) * Q j k) = 0
    simpa only [mul_comm] using (show (∑ k : B, Q j k * r (i, k)) = 0 from congrFun hri j)
  rw [hX, Matrix.mul_add, hC, zero_add, Matrix.mul_assoc, hR, Matrix.mul_zero]

private theorem hammingWeight_eq_sum_entries {I : Type*} [Fintype I] (v : Bits I) :
    HammingWeight v = ∑ i : I, if v i ≠ 0 then 1 else 0 := by
  classical
  rw [HammingWeight, hammingSupport, Finset.card_filter]

private theorem hammingWeight_eq_sum_rows (x : Bits (A × B)) :
    HammingWeight x = ∑ i : A, HammingWeight (rowRestriction i x) := by
  classical
  rw [hammingWeight_eq_sum_entries, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro i _
  rw [hammingWeight_eq_sum_entries]
  rfl

private theorem hammingWeight_eq_sum_columns (x : Bits (A × B)) :
    HammingWeight x = ∑ j : B, HammingWeight (columnRestriction j x) := by
  classical
  rw [hammingWeight_eq_sum_entries, Fintype.sum_prod_type, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  rw [hammingWeight_eq_sum_entries]
  rfl

private theorem heavyLines_mul_cutoff_le {I : Type*} [Fintype I] (weight : I → ℕ) (k : ℕ) :
    (Finset.univ.filter (fun i => k < weight i)).card * (k + 1) ≤ ∑ i, weight i := by
  let H := Finset.univ.filter fun i => k < weight i
  calc
    _ = ∑ _i ∈ H, (k + 1) := by simp [H, Nat.mul_comm]
    _ ≤ ∑ i ∈ H, weight i := by
      refine Finset.sum_le_sum fun i hi => ?_
      exact Nat.succ_le_of_lt (Finset.mem_filter.mp hi).2
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => Nat.zero_le _)

private theorem card_le_of_mul_le_of_lt {count cutoff p weight : ℕ}
    (hCount : count * (cutoff + 1) ≤ weight) (hWeight : weight < (p + 1) * (cutoff + 1)) : count ≤ p := by
  by_contra h
  have hp : p + 1 ≤ count := by omega
  exact (not_le_of_gt hWeight) ((Nat.mul_le_mul_right _ hp).trans hCount)

private theorem sparse_gap_mono_weight {I : Type*} [Fintype I] {S : Submodule Bit (Bits I)}
    {w w' k : ℕ} (hw : w ≤ w') (h : HasSparseIntersectionGap S w' k) : HasSparseIntersectionGap S w k := by
  intro U hU hpos hr
  apply h U _ hpos hr
  unfold IsSpannedByLowWeight at hU ⊢
  apply le_antisymm
  · calc
      U = _ := hU
      _ ≤ _ := by
        apply Submodule.span_mono
        intro x hx
        exact ⟨hx.1, hx.2.trans hw⟩
  · exact Submodule.span_le.mpr fun _ hx => hx.1

/-- The rank and sparse intersection tests give line-count product
expansion once the distances and puncture budgets permit completion. -/
theorem hasProductExpansion_of_light_rank_and_sparse_intersections
    (P : Matrix C A Bit) (Q : Matrix D B Bit) (lineWeight : ℝ) (hLine : 0 ≤ lineWeight)
    (dA dB wA wB pA pB k : ℕ)
    (hdA : HasMinimumDistanceAtLeast (parityCheckKernelCode P.mulVecLin) dA)
    (hdB : HasMinimumDistanceAtLeast (parityCheckKernelCode Q.mulVecLin) dB)
    (hpA : pA < dA) (hpB : pB < dB)
    (hLineA : 2 * lineWeight ≤ (wA + 1 : ℕ)) (hLineB : 2 * lineWeight ≤ (wB + 1 : ℕ))
    (hBudgetA : lineWeight * ((Fintype.card A : ℝ) + Fintype.card B) ≤ ((pA + 1) * (wB + 1) : ℕ))
    (hBudgetB : lineWeight * ((Fintype.card A : ℝ) + Fintype.card B) ≤ ((pB + 1) * (wA + 1) : ℕ))
    (hGapA : HasSparseIntersectionGap P.mulVecLin.ker (wA + pA) k)
    (hGapB : HasSparseIntersectionGap Q.mulVecLin.ker (wB + pB) k)
    (hRank : ∀ X : Matrix A B Bit, P * X * Q.transpose = 0 →
      (HammingWeight (matrixWord X) : ℝ) < lineWeight * ((Fintype.card A : ℝ) + Fintype.card B) → X.rank ≤ k) :
    HasProductExpansion (parityCheckKernelCode P.mulVecLin) (parityCheckKernelCode Q.mulVecLin) lineWeight := by
  classical
  apply hasProductExpansion_of_small_covers _ _ dA dB hdA hdB lineWeight hLine
  intro x hx hlight
  let X := wordMatrix x
  let rows := Finset.univ.filter (fun i : A => wB < HammingWeight (rowRestriction i x))
  let cols := Finset.univ.filter (fun j : B => wA < HammingWeight (columnRestriction j x))
  let S := Finset.univ \ rows
  let T := Finset.univ \ cols
  have hrComp : Finset.univ \ S = rows := by ext i; simp [S]
  have hcComp : Finset.univ \ T = cols := by ext j; simp [T]
  have hrWeight : rows.card * (wB + 1) ≤ HammingWeight x := by
    rw [hammingWeight_eq_sum_rows]
    exact heavyLines_mul_cutoff_le _ _
  have hcWeight : cols.card * (wA + 1) ≤ HammingWeight x := by
    rw [hammingWeight_eq_sum_columns]
    exact heavyLines_mul_cutoff_le _ _
  have hr : rows.card ≤ pA := card_le_of_mul_le_of_lt hrWeight (by exact_mod_cast hlight.trans_le hBudgetA)
  have hc : cols.card ≤ pB := card_le_of_mul_le_of_lt hcWeight (by exact_mod_cast hlight.trans_le hBudgetB)
  have hrD : (Finset.univ \ S).card < dA := by rw [hrComp]; exact hr.trans_lt hpA
  have hcD : (Finset.univ \ T).card < dB := by rw [hcComp]; exact hc.trans_lt hpB
  have hrLight (i : A) (hi : i ∈ S) : HammingWeight (X i) ≤ wB := by
    have hi' := (Finset.mem_sdiff.mp hi).2
    apply Nat.le_of_not_gt
    intro h
    exact hi' (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
  have hcLight (j : B) (hj : j ∈ T) : HammingWeight (X.col j) ≤ wA := by
    have hj' := (Finset.mem_sdiff.mp hj).2
    apply Nat.le_of_not_gt
    intro h
    exact hj' (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
  have hga : HasSparseIntersectionGap P.mulVecLin.ker (wA + (Finset.univ \ S).card) k :=
    sparse_gap_mono_weight (Nat.add_le_add_left (hrComp.symm ▸ hr) _) hGapA
  have hgb : HasSparseIntersectionGap Q.mulVecLin.ker (wB + (Finset.univ \ T).card) k :=
    sparse_gap_mono_weight (Nat.add_le_add_left (hcComp.symm ▸ hc) _) hGapB
  have hProd : P * X * Q.transpose = 0 := matrix_productKernel_of_mem_dualTensorCode P Q x hx
  have hRect := productKernel_light_rectangle_eq_zero P Q X hProd S T dA dB wA wB k
    hdA hdB hrD hcD hcLight hrLight hga hgb (hRank X hProd hlight)
  refine ⟨rows, cols, hr.trans_lt hpA, hc.trans_lt hpB, ?_, ?_⟩
  · rintro ⟨i, j⟩ hij
    apply Finset.mem_union.mpr
    by_cases hi : i ∈ rows
    · exact Or.inl (Finset.mem_product.mpr ⟨hi, Finset.mem_univ j⟩)
    · right
      apply Finset.mem_product.mpr
      refine ⟨Finset.mem_univ i, ?_⟩
      by_contra hj
      exact (Finset.mem_filter.mp hij).2
        (hRect i (Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hi⟩) j (Finset.mem_sdiff.mpr ⟨Finset.mem_univ j, hj⟩))
  · have hR : (2 * lineWeight) * rows.card ≤ (HammingWeight x : ℝ) :=
      (mul_le_mul_of_nonneg_right hLineB (by positivity)).trans (by exact_mod_cast (mul_comm _ _).trans_le hrWeight)
    have hC : (2 * lineWeight) * cols.card ≤ (HammingWeight x : ℝ) :=
      (mul_le_mul_of_nonneg_right hLineA (by positivity)).trans (by exact_mod_cast (mul_comm _ _).trans_le hcWeight)
    nlinarith only [hR, hC]

end

end QLDPCEncoding.Tanner
