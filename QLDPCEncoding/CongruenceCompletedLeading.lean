import QLDPCEncoding.CongruenceScalarRank

/-!
# First monomials in the completed congruence algebra

Total degree followed by lexicographic order gives a first exponent for
each nonzero series. Passing the finite product rule to a quotient that
contains the exponents proves that first exponents add under
multiplication.
-/

namespace QLDPCEncoding.CongruenceSeed

noncomputable section

private def nonzeroCoefficientExponents {N : ℕ} (x : LevelFourCompletion N) :
    Set (DegLex (LevelFourExponent N)) :=
  {e | completedLevelFourCoeff x (ofDegLex e) ≠ 0}

private theorem nonzeroCoefficientExponents_nonempty {N : ℕ} {x : LevelFourCompletion N}
    (hx : x ≠ 0) : (nonzeroCoefficientExponents x).Nonempty := by
  by_contra h
  apply hx
  apply completedLevelFourCoeff_ext
  intro e
  rw [completedLevelFourCoeff_zero]
  by_contra he
  exact h ⟨toDegLex e, he⟩

/-- The exponent of the first nonzero coefficient in degree-lexicographic order. -/
def completedLevelFourFirstExponent {N : ℕ} (x : LevelFourCompletion N) (hx : x ≠ 0) :
    LevelFourExponent N :=
  ofDegLex (wellFounded_lt.min (nonzeroCoefficientExponents x) (nonzeroCoefficientExponents_nonempty hx))

theorem completedLevelFourCoeff_first_ne_zero {N : ℕ} {x : LevelFourCompletion N} (hx : x ≠ 0) :
    completedLevelFourCoeff x (completedLevelFourFirstExponent x hx) ≠ 0 :=
  wellFounded_lt.min_mem _ (nonzeroCoefficientExponents_nonempty hx)

theorem completedLevelFourFirstExponent_le {N : ℕ} {x : LevelFourCompletion N} (hx : x ≠ 0)
    {e : LevelFourExponent N} (he : completedLevelFourCoeff x e ≠ 0) :
    toDegLex (completedLevelFourFirstExponent x hx) ≤ toDegLex e :=
  le_of_not_gt (wellFounded_lt.not_lt_min _ (show toDegLex e ∈ nonzeroCoefficientExponents x from he))

theorem completedLevelFourCoeff_eq_zero_of_lt_first {N : ℕ} {x : LevelFourCompletion N} (hx : x ≠ 0)
    {e : LevelFourExponent N} (he : toDegLex e < toDegLex (completedLevelFourFirstExponent x hx)) :
    completedLevelFourCoeff x e = 0 :=
  not_not.mp (fun h => he.not_ge (completedLevelFourFirstExponent_le hx h))

private theorem completedLevelFourFirstExponent_eq_of_least {N : ℕ} {x : LevelFourCompletion N}
    (hx : x ≠ 0) {e : LevelFourExponent N} (he : completedLevelFourCoeff x e ≠ 0)
    (h : ∀ f : LevelFourExponent N, toDegLex f < toDegLex e → completedLevelFourCoeff x f = 0) :
    completedLevelFourFirstExponent x hx = e :=
  toDegLex.injective (le_antisymm (completedLevelFourFirstExponent_le hx he)
    (le_of_not_gt (fun hf => completedLevelFourCoeff_first_ne_zero hx (h _ hf))))

theorem completedLevelFourCoeff_first_eq_one {N : ℕ} {x : LevelFourCompletion N} (hx : x ≠ 0) :
    completedLevelFourCoeff x (completedLevelFourFirstExponent x hx) = 1 :=
  (by decide : ∀ z : Bit, z ≠ 0 → z = 1) _ (completedLevelFourCoeff_first_ne_zero hx)

theorem completedLevelFourCoeff_monomial {N : ℕ} (e f : LevelFourExponent N) :
    completedLevelFourCoeff (completedLevelFourMonomial N e) f = if e = f then 1 else 0 := by
  classical
  let t := e.degree + f.degree
  have he := levelFourExponent_fits_of_degree_le e (Nat.le_add_right _ _ : e.degree ≤ t)
  have hf := levelFourExponent_fits_of_degree_le f (Nat.le_add_left _ _ : f.degree ≤ t)
  have hm : levelFourAlgebraProject (Fin (N + 1)) t (completedLevelFourMonomial N e) =
      levelFourMonomialBasis N t (levelFourBoundedExponent e he) := by
    rw [completedLevelFourMonomial_project, levelFourMonomialBasis_apply]
    rfl
  have hi : levelFourBoundedExponent e he = levelFourBoundedExponent f hf ↔ e = f := by
    constructor
    · intro h
      have h' := congrArg levelFourUnboundedExponent h
      simpa only [levelFourUnboundedExponent_bounded] using h'
    · rintro rfl
      rfl
  rw [completedLevelFourCoeff_eq_repr _ f hf, hm, Module.Basis.repr_self, Finsupp.single_apply]
  simp only [hi]

theorem completedLevelFourMonomial_ne_zero {N : ℕ} (e : LevelFourExponent N) :
    completedLevelFourMonomial N e ≠ 0 := by
  intro h
  have hc : completedLevelFourCoeff (completedLevelFourMonomial N e) e = 1 := by
    simpa using completedLevelFourCoeff_monomial e e
  rw [h, completedLevelFourCoeff_zero] at hc
  exact zero_ne_one hc

theorem completedLevelFourFirstExponent_monomial {N : ℕ} (e : LevelFourExponent N) :
    completedLevelFourFirstExponent (completedLevelFourMonomial N e) (completedLevelFourMonomial_ne_zero e) = e := by
  apply completedLevelFourFirstExponent_eq_of_least
  · simp [completedLevelFourCoeff_monomial]
  · intro f hf
    have hne : e ≠ f := fun h => hf.ne ((congrArg toDegLex h).symm)
    simp only [completedLevelFourCoeff_monomial, if_neg hne]

private theorem completedLevelFourCoeff_mul_at_or_below_first {N : ℕ} {x y : LevelFourCompletion N}
    (hx : x ≠ 0) (hy : y ≠ 0) {e : LevelFourExponent N}
    (he : toDegLex e ≤ toDegLex (completedLevelFourFirstExponent x hx + completedLevelFourFirstExponent y hy)) :
    completedLevelFourCoeff (x * y) e =
      if completedLevelFourFirstExponent x hx + completedLevelFourFirstExponent y hy = e then 1 else 0 := by
  let a := completedLevelFourFirstExponent x hx
  let c := completedLevelFourFirstExponent y hy
  let t := a.degree + c.degree + e.degree
  let proj := levelFourAlgebraProject (Fin (N + 1)) t
  let basis := levelFourMonomialBasis N t
  have ha := levelFourExponent_fits_of_degree_le a (by unfold t; omega : a.degree ≤ t)
  have hc := levelFourExponent_fits_of_degree_le c (by unfold t; omega : c.degree ≤ t)
  have hk := levelFourExponent_fits_of_degree_le e (by unfold t; omega : e.degree ≤ t)
  let a₀ := levelFourBoundedExponent a ha
  let c₀ := levelFourBoundedExponent c hc
  let k := levelFourBoundedExponent e hk
  have ha₀ : basis.repr (proj x) a₀ ≠ 0 := by
    rw [← completedLevelFourCoeff_eq_repr x a ha]
    exact completedLevelFourCoeff_first_ne_zero hx
  have hc₀ : basis.repr (proj y) c₀ ≠ 0 := by
    rw [← completedLevelFourCoeff_eq_repr y c hc]
    exact completedLevelFourCoeff_first_ne_zero hy
  have hmX (f : LevelFourExponents (Fin (N + 1)) t) (hf : basis.repr (proj x) f ≠ 0) :
      toDegLex (levelFourUnboundedExponent a₀) ≤ toDegLex (levelFourUnboundedExponent f) := by
    rw [show levelFourUnboundedExponent a₀ = a from levelFourUnboundedExponent_bounded a ha]
    exact completedLevelFourFirstExponent_le hx (fun h => hf ((completedLevelFourCoeff_unbounded x f).symm.trans h))
  have hmY (f : LevelFourExponents (Fin (N + 1)) t) (hf : basis.repr (proj y) f ≠ 0) :
      toDegLex (levelFourUnboundedExponent c₀) ≤ toDegLex (levelFourUnboundedExponent f) := by
    rw [show levelFourUnboundedExponent c₀ = c from levelFourUnboundedExponent_bounded c hc]
    exact completedLevelFourFirstExponent_le hy (fun h => hf ((completedLevelFourCoeff_unbounded y f).symm.trans h))
  have horder : toDegLex (levelFourUnboundedExponent k) ≤
      toDegLex (levelFourUnboundedExponent a₀) + toDegLex (levelFourUnboundedExponent c₀) := by
    simpa only [k, a₀, c₀, levelFourUnboundedExponent_bounded, ← toDegLex_add] using he
  rw [completedLevelFourCoeff_eq_repr (x * y) e hk, map_mul]
  simpa only [k, a₀, c₀, levelFourUnboundedExponent_bounded] using
    levelFour_mul_coeff_of_degLex_le ha₀ hc₀ hmX hmY horder

/-- The first exponent of a product is the sum of the first exponents of its factors. -/
theorem completedLevelFourFirstExponent_mul {N : ℕ} {x y : LevelFourCompletion N}
    (hx : x ≠ 0) (hy : y ≠ 0) :
    ∃ hxy : x * y ≠ 0, completedLevelFourFirstExponent (x * y) hxy =
      completedLevelFourFirstExponent x hx + completedLevelFourFirstExponent y hy := by
  let e := completedLevelFourFirstExponent x hx + completedLevelFourFirstExponent y hy
  have he : completedLevelFourCoeff (x * y) e = 1 := by
    have heq := completedLevelFourCoeff_mul_at_or_below_first hx hy (le_refl (toDegLex e))
    change completedLevelFourCoeff (x * y) e = (if e = e then 1 else 0) at heq
    rw [if_pos rfl] at heq
    exact heq
  have hxy : x * y ≠ 0 := fun h => by simp only [h, completedLevelFourCoeff_zero, zero_ne_one] at he
  refine ⟨hxy, completedLevelFourFirstExponent_eq_of_least hxy (he.trans_ne one_ne_zero) ?_⟩
  intro f hf
  have hne : e ≠ f := fun h => hf.ne ((congrArg toDegLex h).symm)
  have heq := completedLevelFourCoeff_mul_at_or_below_first hx hy hf.le
  change completedLevelFourCoeff (x * y) f = (if e = f then 1 else 0) at heq
  rwa [if_neg hne] at heq

/-- Cancelling two first monomials with the same exponent raises
the first exponent whenever the difference is nonzero. -/
theorem completedLevelFourFirstExponent_lt_sub {N : ℕ} {x y : LevelFourCompletion N}
    (hx : x ≠ 0) (hy : y ≠ 0) (hsub : x - y ≠ 0)
    (h : completedLevelFourFirstExponent x hx = completedLevelFourFirstExponent y hy) :
    toDegLex (completedLevelFourFirstExponent x hx) <
      toDegLex (completedLevelFourFirstExponent (x - y) hsub) := by
  let e := completedLevelFourFirstExponent (x - y) hsub
  let a := completedLevelFourFirstExponent x hx
  have he := completedLevelFourCoeff_first_ne_zero hsub
  change completedLevelFourCoeff (x - y) e ≠ 0 at he
  apply lt_of_not_ge
  intro hle
  rcases lt_or_eq_of_le hle with hl | heq
  · have hlt : toDegLex e < toDegLex (completedLevelFourFirstExponent y hy) := by
      rwa [← h]
    rw [completedLevelFourCoeff_sub, completedLevelFourCoeff_eq_zero_of_lt_first hx hl,
      completedLevelFourCoeff_eq_zero_of_lt_first hy hlt, sub_self] at he
    exact he rfl
  · have he' : e = a := toDegLex.injective heq
    have haY : completedLevelFourCoeff y a = 1 :=
      (congrArg (completedLevelFourCoeff y) h).trans (completedLevelFourCoeff_first_eq_one hy)
    rw [he', completedLevelFourCoeff_sub, completedLevelFourCoeff_first_eq_one hx, haY, sub_self] at he
    exact he rfl

theorem levelFourAlgebraProject_eq_zero_of_first_degree_gt {N t : ℕ} {x : LevelFourCompletion N}
    (hx : x ≠ 0)
    (h : Fintype.card (LevelFourIndex (Fin (N + 1))) * (2 ^ t - 1) <
      (completedLevelFourFirstExponent x hx).degree) :
    levelFourAlgebraProject (Fin (N + 1)) t x = 0 := by
  apply (levelFourMonomialBasis N t).repr.injective
  ext e
  simp only [map_zero, Finsupp.zero_apply]
  rw [← completedLevelFourCoeff_unbounded]
  apply completedLevelFourCoeff_eq_zero_of_lt_first hx
  have hfit (i : LevelFourIndex (Fin (N + 1))) : levelFourUnboundedExponent e i < 2 ^ t :=
    (levelFourUnboundedExponent_apply e i).symm ▸ (e i).isLt
  apply Finsupp.DegLex.lt_iff.mpr
  exact Or.inl ((levelFourExponent_degree_le_of_fits _ hfit).trans_lt h)

end

end QLDPCEncoding.CongruenceSeed
