import QLDPCEncoding.CoreReductions
import QEC.Coding.Core.Definitions
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.Order.Floor.Div
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Selecting a large identity block

A term of the determinant supplies a support matching. After putting
it on the diagonal, greedy selection removes each chosen label and its
conflicts. The sparsity bound limits the number removed per choice.
-/

namespace QLDPCEncoding

open QEC.Coding

variable {I : Type*} [DecidableEq I]

private theorem select_without_conflicts (adj : I → I → Prop) [DecidableRel adj]
    (hsym : ∀ {i j}, adj i j → adj j i) (s : Finset I) (D : ℕ)
    (hsize : ∀ i ∈ s, (s.filter fun j => j = i ∨ adj i j).card ≤ D) :
    ∃ independent ⊆ s, s.card ≤ D * independent.card ∧
      ∀ i ∈ independent, ∀ j ∈ independent, i ≠ j → ¬adj i j := by
  by_cases hs : s.Nonempty
  · obtain ⟨i, hi⟩ := hs
    let nearby := s.filter fun j => j = i ∨ adj i j
    let rest := s \ nearby
    have hnear : nearby ⊆ s := Finset.filter_subset _ _
    have hrest : rest ⊆ s := Finset.sdiff_subset
    have hiNear : i ∈ nearby := Finset.mem_filter.mpr ⟨hi, Or.inl rfl⟩
    have hiRest : i ∉ rest := fun h => (Finset.mem_sdiff.mp h).2 hiNear
    have hlt : rest.card < s.card := Finset.card_lt_card
      (Finset.ssubset_iff_subset_ne.mpr ⟨hrest, fun h => hiRest (h ▸ hi)⟩)
    have hsub (j : I) (hj : j ∈ rest) :
        (rest.filter fun k => k = j ∨ adj j k).card ≤ D :=
      (Finset.card_le_card (Finset.filter_subset_filter _ hrest)).trans (hsize j (hrest hj))
    obtain ⟨t, ht, htcard, htsep⟩ := select_without_conflicts adj hsym rest D hsub
    have hiT : i ∉ t := fun h => hiRest (ht h)
    have hsCard : s.card ≤ rest.card + D := by
      have he : rest.card = s.card - nearby.card := Finset.card_sdiff_of_subset hnear
      have hn : nearby.card ≤ D := hsize i hi
      have hm := Finset.card_le_card hnear
      omega
    refine ⟨insert i t, Finset.insert_subset hi (ht.trans hrest), ?_, ?_⟩
    · rw [Finset.card_insert_of_notMem hiT, Nat.mul_succ]
      omega
    · have hsep (x : I) (hx : x ∈ t) : ¬adj i x := fun h =>
        (Finset.mem_sdiff.mp (ht hx)).2 (Finset.mem_filter.mpr ⟨hrest (ht hx), Or.inr h⟩)
      intro x hx y hy hne hxy
      rcases Finset.mem_insert.mp hx with he | hxT
      · subst x
        rcases Finset.mem_insert.mp hy with he | hyT
        · exact hne he.symm
        · exact hsep y hyT hxy
      · rcases Finset.mem_insert.mp hy with he | hyT
        · subst y
          exact hsep x hxT (hsym hxy)
        · exact htsep x hxT y hyT hne hxy
  · have h : s = ∅ := Finset.not_nonempty_iff_eq_empty.mp hs
    subst s
    exact ⟨∅, by simp, by simp, by simp⟩
termination_by s.card
decreasing_by exact hlt

variable [Fintype I]

/-- An invertible binary matrix has a perfect support matching. -/
theorem exists_support_diagonal (M : Matrix I I Bit) (hM : IsUnit M) :
    ∃ number : Equiv.Perm I, ∀ i, M (number i) i = 1 := by
  classical
  by_contra! h
  have hzero : ∀ b : Bit, b ≠ 1 → b = 0 := by decide
  have hd : M.det = 0 := by
    rw [Matrix.det_apply]
    apply Finset.sum_eq_zero
    intro number _
    obtain ⟨i, hi⟩ := h number
    have hz : ∏ j, M (number j) j = 0 :=
      Finset.prod_eq_zero (f := fun j => M (number j) j) (Finset.mem_univ i) (hzero _ hi)
    rw [hz, smul_zero]
  exact ((Matrix.isUnit_iff_isUnit_det M).mp hM).ne_zero hd

/-- Independent pivots of an invertible binary matrix of row and column
weight at most `η` give the stated Schur contraction fraction. -/
theorem exists_diagonal_identity_minor_of_sparse (M : Matrix I I Bit) (hM : IsUnit M)
    (η : ℕ) (hη : 1 ≤ η)
    (hrow : ∀ i, HammingWeight (fun j => M i j) ≤ η)
    (hcol : ∀ j, HammingWeight (fun i => M i j) ≤ η) :
    ∃ (σ : Equiv.Perm I) (chosen : Finset I),
      (∀ i, M (σ i) i = 1) ∧ (Fintype.card I) ⌈/⌉ (2 * η - 1) ≤ chosen.card ∧
      M.submatrix (fun i : chosen => σ i) (fun j : chosen => j.val) = 1 := by
  obtain ⟨σ, hdiag⟩ := exists_support_diagonal M hM
  let N : Matrix I I Bit := M.submatrix σ id
  let adj (i j : I) : Prop := N i j ≠ 0 ∨ N j i ≠ 0
  let : DecidableRel adj := fun i j =>
    show Decidable (N i j ≠ 0 ∨ N j i ≠ 0) from inferInstance
  have hsym : ∀ {i j}, adj i j → adj j i := fun {_ _} h => h.symm
  have hdegree (i : I) (_hi : i ∈ (Finset.univ : Finset I)) :
      (Finset.univ.filter fun j => j = i ∨ adj i j).card ≤ 2 * η - 1 := by
    let row := hammingSupport (fun j => N i j)
    let col := hammingSupport (fun j => N j i)
    have hr : row.card ≤ η := hrow (σ i)
    have hc : col.card ≤ η := by
      have he : HammingWeight (fun j => N j i) = HammingWeight (fun j => M j i) := by
        simp only [HammingWeight, hammingSupport, Finset.card_filter]
        exact Equiv.sum_comp σ (fun j => if M j i ≠ 0 then 1 else 0)
      exact he.le.trans (hcol i)
    have hn : N i i = 1 := hdiag i
    have hmem : i ∈ row ∩ col := by simp [row, col, hammingSupport, hn]
    have hi : 1 ≤ (row ∩ col).card := Finset.card_pos.mpr ⟨i, hmem⟩
    have hunder : (Finset.univ.filter fun j => j = i ∨ adj i j) ⊆ row ∪ col := by
      intro j hj
      rcases (Finset.mem_filter.mp hj).2 with rfl | hj'
      · exact Finset.mem_union_left _ (Finset.mem_inter.mp hmem).1
      · simpa [row, col, hammingSupport] using hj'
    have he := Finset.card_union_add_card_inter row col
    exact (Finset.card_le_card hunder).trans (by omega)
  obtain ⟨chosen, _, hcard, hsep⟩ :=
    select_without_conflicts adj hsym Finset.univ (2 * η - 1) hdegree
  refine ⟨σ, chosen, hdiag, (ceilDiv_le_iff_le_mul (by omega : 0 < 2 * η - 1)).mpr ?_, ?_⟩
  · simpa using hcard
  · apply Matrix.ext
    intro i j
    rw [Matrix.one_apply]
    by_cases he : i = j
    · subst j
      simpa using hdiag i
    · rw [if_neg he]
      by_contra h
      exact hsep i i.property j j.property (fun h' => he (Subtype.ext h')) (Or.inl h)

theorem exists_identity_minor_of_sparse (M : Matrix I I Bit) (hM : IsUnit M)
    (η : ℕ) (hη : 1 ≤ η)
    (hrow : ∀ i, HammingWeight (fun j => M i j) ≤ η)
    (hcol : ∀ j, HammingWeight (fun i => M i j) ≤ η) :
    ∃ (σ : Equiv.Perm I) (chosen : Finset I),
      (Fintype.card I) ⌈/⌉ (2 * η - 1) ≤ chosen.card ∧
      M.submatrix (fun i : chosen => σ i) (fun j : chosen => j.val) = 1 := by
  obtain ⟨σ, chosen, _, hsize, hblock⟩ := exists_diagonal_identity_minor_of_sparse M hM η hη hrow hcol
  exact ⟨σ, chosen, hsize, hblock⟩

end QLDPCEncoding
