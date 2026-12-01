import QLDPCEncoding.CongruenceRootGroups

/-!
# Six eliminations in the three-dimensional seed

Every diagonal pivot of a seed matrix is odd and hence a unit.
Eliminating an off-diagonal entry uses an even transvection and stays
in the original seed. Three eliminations below and three above the
diagonal leave a diagonal seed.
-/

namespace QLDPCEncoding.CongruenceSeed

open Matrix

variable {t : ℕ} {I : Type*} [Fintype I] [DecidableEq I]

theorem reduce_seed_diagonal (g : Group I t) (a : I) : reduce t (g.1.1 a a) = 1 := by
  have h := congrArg (fun M : Matrix I I (ZMod 2) => M a a) ((mem_seed_iff g.1).mp g.2)
  simpa [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.one_apply] using h

theorem reduce_seed_off_diagonal (g : Group I t) {a b : I} (hab : a ≠ b) : reduce t (g.1.1 a b) = 0 := by
  have h := congrArg (fun M : Matrix I I (ZMod 2) => M a b) ((mem_seed_iff g.1).mp g.2)
  simpa [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.one_apply, hab] using h

/-- An even transvection with arbitrary even coefficient. -/
def IsEvenTransvection (g : Group I t) : Prop :=
  ∃ (a b : I) (hab : a ≠ b) (x : EvenEntry t), g = evenTransvection hab x

private def eliminateFactor (g : Group I t) {i j : I} (hij : i ≠ j) : Group I t :=
  evenTransvection hij ⟨-(g.1.1 i j) * (g.1.1 j j)⁻¹, by
    rw [map_mul, map_neg, reduce_seed_off_diagonal g hij, neg_zero, zero_mul]⟩

/-- Subtract a multiple of the pivot row to clear one off-diagonal entry. -/
def eliminateRowEntry (g : Group I t) {i j : I} (hij : i ≠ j) : Group I t := eliminateFactor g hij * g

private theorem eliminate_matrix (g : Group I t) {i j : I} (hij : i ≠ j) :
    (eliminateRowEntry g hij).1.1 = (1 + Matrix.single i j (-(g.1.1 i j) * (g.1.1 j j)⁻¹)) * g.1.1 := by
  change (eliminateFactor g hij).1.1 * g.1.1 = _
  rw [eliminateFactor, evenTransvection_matrix]

theorem eliminateRowEntry_same_row (g : Group I t) {i j : I} (hij : i ≠ j) (b : I) :
    (eliminateRowEntry g hij).1.1 i b = g.1.1 i b + (-(g.1.1 i j) * (g.1.1 j j)⁻¹) * g.1.1 j b := by
  rw [eliminate_matrix, add_mul, Matrix.one_mul, Matrix.add_apply, Matrix.single_mul_apply_same]

theorem eliminateRowEntry_other_row (g : Group I t) {i j a : I} (hij : i ≠ j) (ha : a ≠ i) (b : I) :
    (eliminateRowEntry g hij).1.1 a b = g.1.1 a b := by
  have h := Matrix.single_mul_apply_of_ne (c := -(g.1.1 i j) * (g.1.1 j j)⁻¹) i j a b ha g.1.1
  rw [eliminate_matrix, add_mul, Matrix.one_mul, Matrix.add_apply, h, add_zero]

theorem eliminateRowEntry_pivot (g : Group I t) {i j : I} (hij : i ≠ j) :
    (eliminateRowEntry g hij).1.1 i j = 0 := by
  rw [eliminateRowEntry_same_row, mul_assoc, ZMod.inv_mul_of_unit _ (isUnit_of_reduce_eq_one (reduce_seed_diagonal g j)),
    mul_one, add_neg_cancel]

theorem eliminateRowEntry_zero_source (g : Group I t) {i j b : I} (hij : i ≠ j) (h : g.1.1 j b = 0) (a : I) :
    (eliminateRowEntry g hij).1.1 a b = g.1.1 a b := by
  by_cases ha : a = i
  · subst a
    rw [eliminateRowEntry_same_row, h, mul_zero, add_zero]
  · exact eliminateRowEntry_other_row g hij ha b

private theorem eliminateFactor_inv_isEven (g : Group I t) {i j : I} (hij : i ≠ j) :
    IsEvenTransvection (eliminateFactor g hij)⁻¹ := by
  let x : EvenEntry t := ⟨-(g.1.1 i j) * (g.1.1 j j)⁻¹, by
    rw [map_mul, map_neg, reduce_seed_off_diagonal g hij, neg_zero, zero_mul]⟩
  exact ⟨i, j, hij, evenNeg x, evenTransvection_inv hij x⟩

set_option maxHeartbeats 800000 in
/-- A three-dimensional congruence element is a product of six even
transvections followed by a diagonal seed element. -/
theorem slThree_exists_diagonal_elimination (g : Group (Fin 3) t) :
    ∃ (d : Group (Fin 3) t) (s : List (Group (Fin 3) t)),
      (∀ a b, a ≠ b → d.1.1 a b = 0) ∧ s.length = 6 ∧ g = s.prod * d ∧
        ∀ x ∈ s, IsEvenTransvection x := by
  have h10 : (1 : Fin 3) ≠ 0 := by decide
  have h20 : (2 : Fin 3) ≠ 0 := by decide
  have h21 : (2 : Fin 3) ≠ 1 := by decide
  have h12 : (1 : Fin 3) ≠ 2 := h21.symm
  have h02 : (0 : Fin 3) ≠ 2 := h20.symm
  have h01 : (0 : Fin 3) ≠ 1 := h10.symm
  let g1 := eliminateRowEntry g h10
  let g2 := eliminateRowEntry g1 h20
  let g3 := eliminateRowEntry g2 h21
  let g4 := eliminateRowEntry g3 h12
  let g5 := eliminateRowEntry g4 h02
  let g6 := eliminateRowEntry g5 h01
  have h₁10 : g1.1.1 1 0 = 0 := eliminateRowEntry_pivot g h10
  have h₂10 : g2.1.1 1 0 = 0 := (eliminateRowEntry_other_row g1 h20 h12 0).trans h₁10
  have h₂20 : g2.1.1 2 0 = 0 := eliminateRowEntry_pivot g1 h20
  have h₃10 : g3.1.1 1 0 = 0 := (eliminateRowEntry_other_row g2 h21 h12 0).trans h₂10
  have h₃20 : g3.1.1 2 0 = 0 := (eliminateRowEntry_zero_source g2 h21 h₂10 2).trans h₂20
  have h₃21 : g3.1.1 2 1 = 0 := eliminateRowEntry_pivot g2 h21
  have h₄10 : g4.1.1 1 0 = 0 := (eliminateRowEntry_zero_source g3 h12 h₃20 1).trans h₃10
  have h₄20 : g4.1.1 2 0 = 0 := (eliminateRowEntry_other_row g3 h12 h21 0).trans h₃20
  have h₄21 : g4.1.1 2 1 = 0 := (eliminateRowEntry_other_row g3 h12 h21 1).trans h₃21
  have h₄12 : g4.1.1 1 2 = 0 := eliminateRowEntry_pivot g3 h12
  have h₅10 : g5.1.1 1 0 = 0 := (eliminateRowEntry_other_row g4 h02 h10 0).trans h₄10
  have h₅20 : g5.1.1 2 0 = 0 := (eliminateRowEntry_other_row g4 h02 h20 0).trans h₄20
  have h₅21 : g5.1.1 2 1 = 0 := (eliminateRowEntry_other_row g4 h02 h20 1).trans h₄21
  have h₅12 : g5.1.1 1 2 = 0 := (eliminateRowEntry_other_row g4 h02 h10 2).trans h₄12
  have h₅02 : g5.1.1 0 2 = 0 := eliminateRowEntry_pivot g4 h02
  have h₆10 : g6.1.1 1 0 = 0 := (eliminateRowEntry_other_row g5 h01 h10 0).trans h₅10
  have h₆20 : g6.1.1 2 0 = 0 := (eliminateRowEntry_other_row g5 h01 h20 0).trans h₅20
  have h₆21 : g6.1.1 2 1 = 0 := (eliminateRowEntry_other_row g5 h01 h20 1).trans h₅21
  have h₆12 : g6.1.1 1 2 = 0 := (eliminateRowEntry_other_row g5 h01 h10 2).trans h₅12
  have h₆02 : g6.1.1 0 2 = 0 := (eliminateRowEntry_zero_source g5 h01 h₅12 0).trans h₅02
  have h₆01 : g6.1.1 0 1 = 0 := eliminateRowEntry_pivot g5 h01
  let s := [(eliminateFactor g h10)⁻¹, (eliminateFactor g1 h20)⁻¹, (eliminateFactor g2 h21)⁻¹,
    (eliminateFactor g3 h12)⁻¹, (eliminateFactor g4 h02)⁻¹, (eliminateFactor g5 h01)⁻¹]
  refine ⟨g6, s, ?_, rfl, ?_, ?_⟩
  · intro a b hab
    fin_cases a <;> fin_cases b
    · exact (hab rfl).elim
    · exact h₆01
    · exact h₆02
    · exact h₆10
    · exact (hab rfl).elim
    · exact h₆12
    · exact h₆20
    · exact h₆21
    · exact (hab rfl).elim
  · simp only [s, List.prod_cons, List.prod_nil, mul_one, mul_assoc]
    unfold g6
    simp only [eliminateRowEntry, inv_mul_cancel_left]
    unfold g5
    simp only [eliminateRowEntry, inv_mul_cancel_left]
    unfold g4
    simp only [eliminateRowEntry, inv_mul_cancel_left]
    unfold g3
    simp only [eliminateRowEntry, inv_mul_cancel_left]
    unfold g2
    simp only [eliminateRowEntry, inv_mul_cancel_left]
    unfold g1
    simp only [eliminateRowEntry, inv_mul_cancel_left]
  · intro x hx
    simp only [s, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> exact eliminateFactor_inv_isEven _ _

end QLDPCEncoding.CongruenceSeed
