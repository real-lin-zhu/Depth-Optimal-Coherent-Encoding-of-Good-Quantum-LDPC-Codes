import QLDPCEncoding.CongruenceSeed

/-!
# Generators for the two-dimensional congruence seed

Even row and column additions reduce a seed matrix to an odd
diagonal. A diagonal congruent to the identity modulo four comes
from four even additions. The negative identity accounts for the
other odd diagonals.
-/

namespace QLDPCEncoding.CongruenceSeed

open Matrix

variable {t : ℕ}

theorem reduce_two (t : ℕ) : reduce t (2 : Coeff t) = 0 := by
  simpa only [map_ofNat] using (show (2 : ZMod 2) = 0 by decide)

private theorem neg_one_mod_two : (-1 : ZMod 2) = 1 := by decide

def scaledEven (x : Coeff t) : EvenEntry t :=
  ⟨2 * x, by rw [map_mul, reduce_two, zero_mul]⟩

def evenMul (x : EvenEntry t) (y : Coeff t) : EvenEntry t :=
  ⟨x.1 * y, by rw [map_mul, x.2, zero_mul]⟩

def evenNeg (x : EvenEntry t) : EvenEntry t :=
  ⟨-x.1, by rw [map_neg, x.2, neg_zero]⟩

/-- An elementary transvection with even coefficient belongs to
the actual congruence kernel. -/
def evenTransvection {I : Type*} [Fintype I] [DecidableEq I] {i j : I} (hij : i ≠ j) (x : EvenEntry t) : Group I t :=
  ⟨Matrix.SpecialLinearGroup.transvection hij x.1, (mem_seed_iff _).mpr (by
    rw [Matrix.SpecialLinearGroup.transvection_coe, map_add, map_one]
    refine add_eq_left.mpr (Matrix.ext fun a b => ?_)
    change reduce t (Matrix.single i j x.1 a b) = 0
    by_cases h : i = a ∧ j = b
    · rcases h with ⟨rfl, rfl⟩
      rw [Matrix.single_apply_same, x.2]
    · rw [Matrix.single_apply_of_ne i j x.1 a b h, map_zero])⟩

theorem evenTransvection_inv {I : Type*} [Fintype I] [DecidableEq I] {i j : I}
    (hij : i ≠ j) (x : EvenEntry t) :
    (evenTransvection hij x)⁻¹ = evenTransvection hij (evenNeg x) :=
  Subtype.ext (Matrix.SpecialLinearGroup.transvection_inv hij x.1)

private abbrev upper (x : EvenEntry t) := evenTransvection (I := Fin 2) (i := 0) (j := 1) zero_ne_one x

private abbrev lower (x : EvenEntry t) := evenTransvection (I := Fin 2) (i := 1) (j := 0) one_ne_zero x

private theorem upper_matrix (x : EvenEntry t) : (upper x).1.1 = !![1, x.1; 0, 1] := by
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [evenTransvection, Matrix.SpecialLinearGroup.transvection_coe]

private theorem lower_matrix (x : EvenEntry t) : (lower x).1.1 = !![1, 0; x.1, 1] := by
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [evenTransvection, Matrix.SpecialLinearGroup.transvection_coe]

theorem reduce_inv_of_reduce_eq_one (a : Coeff t) (ha : reduce t a = 1) :
    reduce t a⁻¹ = 1 := by
  have h := congrArg (reduce t) (ZMod.inv_mul_of_unit a (isUnit_of_reduce_eq_one ha))
  simpa only [map_mul, ha, mul_one, map_one] using h

private def diagSeed (a : Coeff t) (ha : reduce t a = 1) : Group (Fin 2) t :=
  ⟨⟨!![a, 0; 0, a⁻¹], by
    rw [Matrix.det_fin_two_of, zero_mul, sub_zero, ZMod.mul_inv_of_unit a (isUnit_of_reduce_eq_one ha)]⟩,
    (mem_seed_iff _).mpr (by
      apply Matrix.ext
      intro i j
      fin_cases i <;> fin_cases j <;>
        simp [RingHom.mapMatrix_apply, Matrix.map_apply, ha, reduce_inv_of_reduce_eq_one a ha])⟩

private def minusIdentity (t : ℕ) : Group (Fin 2) t :=
  diagSeed (-1) (by rw [map_neg, map_one, neg_one_mod_two])

private theorem minusIdentity_inv (t : ℕ) : (minusIdentity t)⁻¹ = minusIdentity t := by
  apply inv_eq_of_mul_eq_one_left
  apply Subtype.ext
  apply Subtype.ext
  change !![-1, 0; 0, (-1 : Coeff t)⁻¹] * !![-1, 0; 0, (-1 : Coeff t)⁻¹] = 1
  simp [ZMod.inv_neg_one, Matrix.one_fin_two]

/-- The fixed labelled list of reductions of `-I`,
`I ± 2 E₁₂` and `I ± 2 E₂₁`. -/
def slTwoGenerators (t : ℕ) : Fin 5 → Group (Fin 2) t :=
  let two := scaledEven (1 : Coeff t)
  ![minusIdentity t, upper two, upper (evenNeg two), lower two, lower (evenNeg two)]

def slTwoInverseLabels : Equiv.Perm (Fin 5) where
  toFun := ![0, 2, 1, 4, 3]
  invFun := ![0, 2, 1, 4, 3]
  left_inv i := by fin_cases i <;> rfl
  right_inv i := by fin_cases i <;> rfl

theorem slTwoGenerators_inverse (t : ℕ) (i : Fin 5) :
    slTwoGenerators t (slTwoInverseLabels i) = (slTwoGenerators t i)⁻¹ := by
  fin_cases i
  · exact (minusIdentity_inv t).symm
  · exact (evenTransvection_inv zero_ne_one _).symm
  · change upper (scaledEven (1 : Coeff t)) = (upper (evenNeg (scaledEven (1 : Coeff t))))⁻¹
    simpa only [inv_inv] using congrArg (fun g : Group (Fin 2) t => g⁻¹)
      (evenTransvection_inv zero_ne_one (scaledEven (1 : Coeff t)))
  · exact (evenTransvection_inv one_ne_zero _).symm
  · change lower (scaledEven (1 : Coeff t)) = (lower (evenNeg (scaledEven (1 : Coeff t))))⁻¹
    simpa only [inv_inv] using congrArg (fun g : Group (Fin 2) t => g⁻¹)
      (evenTransvection_inv one_ne_zero (scaledEven (1 : Coeff t)))

private theorem transvection_two_pow {i j : Fin 2} (hij : i ≠ j) (k : ℕ) :
    evenTransvection hij (scaledEven (1 : Coeff t)) ^ k = evenTransvection hij (scaledEven (k : Coeff t)) := by
  apply Subtype.ext
  change Matrix.SpecialLinearGroup.transvection hij (2 * 1 : Coeff t) ^ k =
    Matrix.SpecialLinearGroup.transvection hij (2 * (k : Coeff t))
  induction k with
  | zero => simp
  | succ k ih =>
    simp only [pow_succ (Matrix.SpecialLinearGroup.transvection hij (2 * 1 : Coeff t)) k,
      ih, Nat.cast_succ, mul_add, Matrix.SpecialLinearGroup.transvection_add]

private theorem exists_transvection_pow {i j : Fin 2} (hij : i ≠ j) (x : EvenEntry t) :
    ∃ k : ℕ, evenTransvection hij (scaledEven (1 : Coeff t)) ^ k = evenTransvection hij x := by
  obtain ⟨k, hk⟩ := (evenDigitEquiv t).surjective x
  refine ⟨k.val, (transvection_two_pow hij k.val).trans ?_⟩
  apply congrArg (evenTransvection hij)
  apply Subtype.ext
  change 2 * (k.val : Coeff t) = x.1
  have h := congrArg Subtype.val hk
  change ((2 * k.val : ℕ) : Coeff t) = x.1 at h
  simpa only [Nat.cast_mul, Nat.cast_two] using h

private theorem diagonal_neg (a : Coeff t) (ha : reduce t a = 1) :
    diagSeed (-a) (by rw [map_neg, ha, neg_one_mod_two]) = minusIdentity t * diagSeed a ha := by
  apply Subtype.ext
  apply Subtype.ext
  change !![-a, 0; 0, (-a)⁻¹] = !![-1, 0; 0, (-1 : Coeff t)⁻¹] * !![a, 0; 0, a⁻¹]
  have hn : (-a)⁻¹ = -a⁻¹ :=
    ZMod.inv_eq_of_mul_eq_one _ (-a) (-a⁻¹) (by rw [neg_mul_neg, ZMod.mul_inv_of_unit a (isUnit_of_reduce_eq_one ha)])
  simp [hn, ZMod.inv_neg_one]

private theorem factor_matrix (a b c : Coeff t) (ha : IsUnit a) :
    !![1, 0; c * a⁻¹, 1] * !![a, 0; 0, a⁻¹] * !![1, b * a⁻¹; 0, 1] =
      !![a, b; c, (1 + b * c) * a⁻¹] := by
  have hc : c * a⁻¹ * a = c := by rw [mul_assoc, ZMod.inv_mul_of_unit a ha, mul_one]
  have hb : a * (b * a⁻¹) = b := by rw [mul_comm b, ← mul_assoc, ZMod.mul_inv_of_unit a ha, one_mul]
  have hd : c * (b * a⁻¹) + a⁻¹ = (1 + b * c) * a⁻¹ := by ring
  simp [hc, hb, hd]

private theorem diagonal_mod_four_mem (K : Subgroup (Group (Fin 2) t))
    (hU : ∀ x, upper x ∈ K) (hL : ∀ x, lower x ∈ K) (x : Coeff t) :
    diagSeed (1 + 2 * (2 * x)) (by rw [map_add, map_one, map_mul, reduce_two, zero_mul, add_zero]) ∈ K := by
  let b := scaledEven (1 : Coeff t)
  let c := scaledEven x
  let a := 1 + b.1 * c.1
  have ha : reduce t a = 1 := by rw [show a = 1 + b.1 * c.1 from rfl, map_add, map_one, map_mul, b.2, zero_mul, add_zero]
  let l := lower (evenMul c a⁻¹)
  let u := upper (evenMul b a⁻¹)
  have hfact : upper b * lower c = l * diagSeed a ha * u := by
    apply Subtype.ext
    apply Subtype.ext
    change (upper b).1.1 * (lower c).1.1 = l.1.1 * !![a, 0; 0, a⁻¹] * u.1.1
    dsimp only [l, u]
    rw [upper_matrix, lower_matrix, lower_matrix, upper_matrix]
    change !![1, b.1; 0, 1] * !![1, 0; c.1, 1] =
      !![1, 0; c.1 * a⁻¹, 1] * !![a, 0; 0, a⁻¹] * !![1, b.1 * a⁻¹; 0, 1]
    rw [factor_matrix _ _ _ (isUnit_of_reduce_eq_one ha)]
    simp [a, ZMod.mul_inv_of_unit _ (isUnit_of_reduce_eq_one ha)]
  have hm : l⁻¹ * (upper b * lower c) * u⁻¹ ∈ K :=
    K.mul_mem (K.mul_mem (K.inv_mem (hL _)) (K.mul_mem (hU _) (hL _))) (K.inv_mem (hU _))
  rw [hfact, ← mul_assoc l⁻¹ (l * diagSeed a ha) u, ← mul_assoc l⁻¹ l, inv_mul_cancel, one_mul,
    mul_inv_cancel_right] at hm
  simpa only [a, b, c, scaledEven, mul_one] using hm

/-- An odd entry or its negative has a signed representative congruent to one modulo four. -/
theorem odd_eq_one_add_four_or_neg (a : Coeff t) (ha : reduce t a = 1) :
    (∃ x : Coeff t, a = 1 + 2 * (2 * x)) ∨ (∃ x : Coeff t, -a = 1 + 2 * (2 * x)) := by
  let y : EvenEntry t := ⟨a - 1, by rw [map_sub, ha, map_one, sub_self]⟩
  obtain ⟨k, hk⟩ := (evenDigitEquiv t).surjective y
  have hy := congrArg Subtype.val hk
  change ((2 * k.val : ℕ) : Coeff t) = a - 1 at hy
  have haddr : a = 1 + 2 * (k.val : Coeff t) := by
    rw [Nat.cast_mul, Nat.cast_two] at hy
    rw [hy, add_comm, sub_add_cancel]
  by_cases he : Even k.val
  · obtain ⟨r, hr⟩ := he
    exact .inl ⟨r, by rw [haddr, hr]; push_cast; ring⟩
  · have ho : k.val % 2 = 1 := by
      by_contra hn
      exact he (Nat.even_iff.mpr (by omega))
    have hk' : k.val = 2 * (k.val / 2) + 1 := by omega
    let x : Coeff t := -((k.val / 2 : ℕ) : Coeff t) - 1
    refine .inr ⟨x, ?_⟩
    dsimp [x]
    conv_lhs => rw [haddr, hk']
    push_cast
    ring

private theorem all_diagonals_mem (K : Subgroup (Group (Fin 2) t)) (hSign : minusIdentity t ∈ K)
    (hU : ∀ x, upper x ∈ K) (hL : ∀ x, lower x ∈ K) (a : Coeff t) (ha : reduce t a = 1) :
    diagSeed a ha ∈ K := by
  rcases odd_eq_one_add_four_or_neg a ha with ⟨x, hx⟩ | ⟨x, hneg⟩
  · simpa only [← hx] using diagonal_mod_four_mem K hU hL x
  · have hD : diagSeed (-a) (by rw [map_neg, ha, neg_one_mod_two]) ∈ K := by
      simpa only [← hneg] using diagonal_mod_four_mem K hU hL x
    have hnegD := diagonal_neg (-a) (by rw [map_neg, ha, neg_one_mod_two])
    have hD' := K.mul_mem hSign hD
    rw [← hnegD] at hD'
    simpa only [neg_neg] using hD'

/-- The five stated elements generate every finite level of the
two-dimensional congruence seed. -/
theorem slTwoGenerators_closure (t : ℕ) :
    Subgroup.closure (Set.range (slTwoGenerators t)) = ⊤ := by
  let K := Subgroup.closure (Set.range (slTwoGenerators t))
  have hSign : minusIdentity t ∈ K := Subgroup.subset_closure ⟨0, rfl⟩
  have hU (x : EvenEntry t) : upper x ∈ K := by
    obtain ⟨k, hk⟩ := exists_transvection_pow zero_ne_one x
    change evenTransvection (I := Fin 2) zero_ne_one x ∈ K
    rw [← hk]
    exact K.pow_mem (Subgroup.subset_closure ⟨1, rfl⟩) k
  have hL (x : EvenEntry t) : lower x ∈ K := by
    obtain ⟨k, hk⟩ := exists_transvection_pow one_ne_zero x
    change evenTransvection (I := Fin 2) one_ne_zero x ∈ K
    rw [← hk]
    exact K.pow_mem (Subgroup.subset_closure ⟨3, rfl⟩) k
  apply top_unique
  intro g _
  let p := (slTwoAddressEquiv t).symm g
  let b := evenDigitEquiv t p.2.1
  let c := evenDigitEquiv t p.2.2
  let a := 1 + (evenDigitEquiv t p.1).1
  have ha : reduce t a = 1 := by
    change reduce t (1 + (evenDigitEquiv t p.1).1) = 1
    rw [map_add, map_one, (evenDigitEquiv t p.1).2, add_zero]
  have hg : g.1.1 = !![a, b.1; c.1, (1 + b.1 * c.1) * a⁻¹] := by
    have h := slTwoAddressEquiv_matrix t p
    change (slTwoAddressEquiv t ((slTwoAddressEquiv t).symm g)).1.1 = _ at h
    rwa [Equiv.apply_symm_apply] at h
  have hfactor : g = lower (evenMul c a⁻¹) * diagSeed a ha * upper (evenMul b a⁻¹) := by
    apply Subtype.ext
    apply Subtype.ext
    change g.1.1 = (lower (evenMul c a⁻¹)).1.1 * !![a, 0; 0, a⁻¹] * (upper (evenMul b a⁻¹)).1.1
    rw [hg, lower_matrix, upper_matrix]
    exact (factor_matrix a b.1 c.1 (isUnit_of_reduce_eq_one ha)).symm
  rw [hfactor]
  exact K.mul_mem (K.mul_mem (hL _) (all_diagonals_mem K hSign hU hL a ha)) (hU _)

end QLDPCEncoding.CongruenceSeed
