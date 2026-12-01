import QLDPCEncoding.CongruenceElimination

/-!
# Bounded factorization of diagonal congruence elements

A diagonal matrix supported on two coordinates factors into four even
transvections if its pivot is one modulo four. A diagonal sign handles
the other odd pivots. Two such pairs generate all diagonal matrices in
the three-dimensional seed.
-/

namespace QLDPCEncoding.CongruenceSeed

open Matrix

variable {t : ℕ} {I : Type*} [Fintype I] [DecidableEq I]

private def pairEntries (i j : I) (a : Coeff t) (k : I) : Coeff t :=
  if k = i then a else if k = j then a⁻¹ else 1

/-- An odd unit on one coordinate and its inverse on another. -/
def pairDiagonal {i j : I} (hij : i ≠ j) (a : Coeff t) (ha : reduce t a = 1) : Group I t :=
  ⟨⟨Matrix.diagonal (pairEntries i j a), by
      simp [pairEntries, Finset.prod_ite, hij.symm,
        Finset.card_eq_one (s := {k : I | k = i}).2 ⟨i, by grind⟩,
        ZMod.mul_inv_of_unit a (isUnit_of_reduce_eq_one ha)]⟩,
    (mem_seed_iff _).mpr (by
      apply Matrix.ext
      intro k l
      by_cases hkl : k = l
      · subst l
        by_cases hi : k = i <;> by_cases hj : k = j <;>
          simp [RingHom.mapMatrix_apply, pairEntries, hi, hj, ha, hij.symm, reduce_inv_of_reduce_eq_one a ha]
      · simp [RingHom.mapMatrix_apply, hkl])⟩

private theorem odd_neg (a : Coeff t) (ha : reduce t a = 1) : reduce t (-a) = 1 := by
  rw [map_neg, ha]
  decide

/-- Signs on two coordinates preserve the determinant and the reduction. -/
def pairSign (t : ℕ) {i j : I} (hij : i ≠ j) : Group I t :=
  pairDiagonal hij (-1) (odd_neg 1 (map_one _))

private theorem pairDiagonal_one {i j : I} (hij : i ≠ j) : pairDiagonal (t := t) hij 1 (map_one _) = 1 := by
  apply Subtype.ext
  apply Subtype.ext
  change Matrix.diagonal (pairEntries i j (1 : Coeff t)) = 1
  rw [← Matrix.diagonal_one]
  congr 1
  funext k
  simp [pairEntries, ZMod.inv_one]

private theorem pairDiagonal_mul {i j : I} (hij : i ≠ j) (a b : Coeff t)
    (ha : reduce t a = 1) (hb : reduce t b = 1) :
    pairDiagonal hij a ha * pairDiagonal hij b hb = pairDiagonal hij (a * b) (by rw [map_mul, ha, hb, mul_one]) := by
  have hInv : (a * b)⁻¹ = a⁻¹ * b⁻¹ := by
    apply ZMod.inv_eq_of_mul_eq_one
    calc
      (a * b) * (a⁻¹ * b⁻¹) = (a * a⁻¹) * (b * b⁻¹) := by ring
      _ = 1 := by rw [ZMod.mul_inv_of_unit a (isUnit_of_reduce_eq_one ha),
        ZMod.mul_inv_of_unit b (isUnit_of_reduce_eq_one hb), mul_one]
  apply Subtype.ext
  apply Subtype.ext
  change Matrix.diagonal (pairEntries i j a) * Matrix.diagonal (pairEntries i j b) =
    Matrix.diagonal (pairEntries i j (a * b))
  rw [Matrix.diagonal_mul_diagonal]
  congr 1
  funext k
  by_cases hi : k = i <;> by_cases hj : k = j <;> simp [pairEntries, hi, hj, hij.symm, hInv]

theorem pairSign_inv (t : ℕ) {i j : I} (hij : i ≠ j) : (pairSign t hij)⁻¹ = pairSign t hij := by
  apply inv_eq_of_mul_eq_one_left
  rw [pairSign, pairDiagonal_mul]
  simpa only [neg_mul_neg, one_mul] using pairDiagonal_one (t := t) hij

private theorem transvection_pair_factor {i j : I} (hij : i ≠ j) (b c : EvenEntry t)
    (a : Coeff t) (ha : reduce t a = 1) (ha' : a = 1 + b.1 * c.1) :
    evenTransvection hij b * evenTransvection hij.symm c =
      evenTransvection hij.symm (evenMul c a⁻¹) * pairDiagonal hij a ha * evenTransvection hij (evenMul b a⁻¹) := by
  let D := Matrix.diagonal (pairEntries i j a)
  have hUnit := isUnit_of_reduce_eq_one ha
  have hLower : c.1 * a⁻¹ * a = c.1 := by rw [mul_assoc, ZMod.inv_mul_of_unit a hUnit, mul_one]
  have hUpper : a * (b.1 * a⁻¹) = b.1 := by rw [mul_comm b.1, ← mul_assoc, ZMod.mul_inv_of_unit a hUnit, one_mul]
  have hFinal : a⁻¹ + c.1 * (b.1 * a⁻¹) = 1 := calc
    _ = a * a⁻¹ := by rw [ha']; ring
    _ = 1 := ZMod.mul_inv_of_unit a hUnit
  have hDLeft : Matrix.single j i (c.1 * a⁻¹) * D = Matrix.single j i c.1 := by
    ext k l
    by_cases h : j = k ∧ i = l
    · rcases h with ⟨rfl, rfl⟩
      simp [D, pairEntries, hLower]
    · simp [D, h]
  have hDRight : D * Matrix.single i j (b.1 * a⁻¹) = Matrix.single i j b.1 := by
    ext k l
    by_cases h : i = k ∧ j = l
    · rcases h with ⟨rfl, rfl⟩
      simp [D, pairEntries, hUpper]
    · simp [D, h]
  have hD : D + Matrix.single j j (c.1 * (b.1 * a⁻¹)) = 1 + Matrix.single i i (b.1 * c.1) := by
    ext k l
    by_cases hkl : k = l
    · subst l
      by_cases hi : k = i
      · subst k
        simp [D, pairEntries, hij.symm, ha']
      · by_cases hj : k = j
        · subst k
          simp [D, pairEntries, hij, hij.symm, hFinal]
        · simp [D, pairEntries, hi, Ne.symm hi, hj, Ne.symm hj]
    · simp [D, hkl,
        show ¬(i = k ∧ i = l) from fun h => hkl (h.1.symm.trans h.2),
        show ¬(j = k ∧ j = l) from fun h => hkl (h.1.symm.trans h.2)]
  apply Subtype.ext
  apply Subtype.ext
  change (evenTransvection hij b).1.1 * (evenTransvection hij.symm c).1.1 =
    (evenTransvection hij.symm (evenMul c a⁻¹)).1.1 * D * (evenTransvection hij (evenMul b a⁻¹)).1.1
  simp only [evenTransvection_matrix, evenMul, add_mul, mul_add, Matrix.one_mul, Matrix.mul_one,
    hDLeft, hDRight, Matrix.single_mul_single_same]
  rw [show D + Matrix.single j i c.1 + (Matrix.single i j b.1 + Matrix.single j j (c.1 * (b.1 * a⁻¹))) =
      (D + Matrix.single j j (c.1 * (b.1 * a⁻¹))) + Matrix.single j i c.1 + Matrix.single i j b.1 by abel, hD]
  abel

private theorem pairDiagonal_mod_four_factors {i j : I} (hij : i ≠ j) (a : Coeff t)
    (ha : reduce t a = 1) (z : Coeff t) (hz : a = 1 + 2 * (2 * z)) :
    ∃ s : List (Group I t), s.length = 4 ∧ pairDiagonal hij a ha = s.prod ∧
      ∀ g ∈ s, IsEvenTransvection g := by
  let b := scaledEven (1 : Coeff t)
  let c := scaledEven z
  let l := evenMul c a⁻¹
  let u := evenMul b a⁻¹
  have ha' : a = 1 + b.1 * c.1 := by simpa [b, c, scaledEven] using hz
  let s := [evenTransvection hij.symm (evenNeg l), evenTransvection hij b,
    evenTransvection hij.symm c, evenTransvection hij (evenNeg u)]
  refine ⟨s, rfl, ?_, ?_⟩
  · have h := transvection_pair_factor hij b c a ha ha'
    change _ = evenTransvection hij.symm l * pairDiagonal hij a ha * evenTransvection hij u at h
    simp only [s, List.prod_cons, List.prod_nil, mul_one, ← evenTransvection_inv]
    rw [← mul_assoc (evenTransvection hij b), h]
    simp only [mul_assoc, mul_inv_cancel, mul_one, inv_mul_cancel_left]
  · intro g hg
    simp only [s, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl <;> exact ⟨_, _, _, _, rfl⟩

private theorem pairDiagonal_factors {i j : I} (hij : i ≠ j) (a : Coeff t) (ha : reduce t a = 1) :
    ∃ s : List (Group I t), s.length ≤ 5 ∧ pairDiagonal hij a ha = s.prod ∧
      ∀ g ∈ s, IsEvenTransvection g ∨ ∃ (a b : I) (hab : a ≠ b), g = pairSign t hab := by
  rcases odd_eq_one_add_four_or_neg a ha with ⟨z, hz⟩ | ⟨z, hz⟩
  · obtain ⟨s, hs, hprod, hT⟩ := pairDiagonal_mod_four_factors hij a ha z hz
    exact ⟨s, hs.le.trans (by decide), hprod, fun g hg => .inl (hT g hg)⟩
  · obtain ⟨s, hs, hprod, hT⟩ := pairDiagonal_mod_four_factors hij (-a) (odd_neg a ha) z hz
    refine ⟨pairSign t hij :: s, by simp [hs], ?_, ?_⟩
    · simp only [List.prod_cons, ← hprod, pairSign, pairDiagonal_mul, neg_mul_neg, one_mul]
    · intro g hg
      rcases List.mem_cons.mp hg with rfl | hg
      · exact .inr ⟨i, j, hij, rfl⟩
      · exact .inl (hT g hg)

private theorem slThree_diagonal_eq_pairs (d : Group (Fin 3) t) (hd : ∀ a b, a ≠ b → d.1.1 a b = 0) :
    ∃ (a b : Coeff t) (ha : reduce t a = 1) (hb : reduce t b = 1),
      d = pairDiagonal (i := 0) (j := 1) (by decide) a ha * pairDiagonal (i := 1) (j := 2) (by decide) b hb := by
  let a := d.1.1 0 0
  let b := d.1.1 1 1
  let c := d.1.1 2 2
  have ha := reduce_seed_diagonal d 0
  have hb := reduce_seed_diagonal d 1
  have hdet : a * b * c = 1 := by
    have h := d.1.2
    rw [Matrix.det_fin_three] at h
    norm_num [hd 0 1 (by decide), hd 0 2 (by decide), hd 1 0 (by decide), hd 1 2 (by decide),
      hd 2 0 (by decide), hd 2 1 (by decide)] at h
    simpa [a, b, c, mul_assoc] using h
  have hc : (a * b)⁻¹ = c := ZMod.inv_eq_of_mul_eq_one _ _ _ hdet
  have hmiddle : a⁻¹ * (a * b) = b := by rw [← mul_assoc, ZMod.inv_mul_of_unit a (isUnit_of_reduce_eq_one ha), one_mul]
  refine ⟨a, a * b, ha, by rw [map_mul, ha, hb, mul_one], ?_⟩
  apply Subtype.ext
  apply Subtype.ext
  change d.1.1 = Matrix.diagonal (pairEntries 0 1 a) * Matrix.diagonal (pairEntries 1 2 (a * b))
  rw [Matrix.diagonal_mul_diagonal]
  ext i j
  by_cases hij : i = j
  · subst j
    fin_cases i <;> simp [pairEntries, hc, hmiddle, a, b, c, Fin.isValue]
  · rw [hd i j hij, Matrix.diagonal_apply_ne _ hij]

/-- Every element of the three-dimensional congruence seed is a product
of at most sixteen even transvections and fixed diagonal signs. -/
theorem slThree_bounded_factors (g : Group (Fin 3) t) :
    ∃ s : List (Group (Fin 3) t), s.length ≤ 16 ∧ g = s.prod ∧
      ∀ x ∈ s, IsEvenTransvection x ∨ ∃ (a b : Fin 3) (hab : a ≠ b), x = pairSign t hab := by
  obtain ⟨d, s, hd, hs, hg, hT⟩ := slThree_exists_diagonal_elimination g
  obtain ⟨a, b, ha, hb, hp⟩ := slThree_diagonal_eq_pairs d hd
  obtain ⟨u, hu, huProd, huMem⟩ := pairDiagonal_factors (i := (0 : Fin 3)) (j := 1) (by decide) a ha
  obtain ⟨v, hv, hvProd, hvMem⟩ := pairDiagonal_factors (i := (1 : Fin 3)) (j := 2) (by decide) b hb
  refine ⟨s ++ u ++ v, by simp only [List.length_append, hs]; omega, ?_, ?_⟩
  · simp only [List.prod_append, hg, hp, huProd, hvProd, mul_assoc]
  · intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · rcases List.mem_append.mp hx with hx | hx
      · exact .inl (hT x hx)
      · exact huMem x hx
    · exact hvMem x hx

end QLDPCEncoding.CongruenceSeed
