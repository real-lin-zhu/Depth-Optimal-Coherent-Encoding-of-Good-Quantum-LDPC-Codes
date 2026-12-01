import QLDPCEncoding.CongruenceCompletedAlgebra
import Mathlib.Data.Finsupp.Weight

/-!
# Monomial coefficients of the completed congruence algebra

Each exponent vector fits at a finite level, and reduction preserves its
coefficient at every deeper level. Conversely an arbitrary function of
the exponent vector gives a compatible series by filling the finite
monomial bases.
-/

namespace QLDPCEncoding.CongruenceSeed

noncomputable section

abbrev LevelFourCompletion (N : ℕ) := completedLevelFourAlgebra (Fin (N + 1))

abbrev LevelFourExponent (N : ℕ) := LevelFourIndex (Fin (N + 1)) →₀ ℕ

/-- Regard a bounded exponent vector as an unrestricted monomial index. -/
def levelFourUnboundedExponent {N t : ℕ}
    (e : LevelFourExponents (Fin (N + 1)) t) : LevelFourExponent N :=
  (Finsupp.linearEquivFunOnFinite ℕ ℕ _).symm (fun i => (e i).val)

@[simp] theorem levelFourUnboundedExponent_apply {N t : ℕ}
    (e : LevelFourExponents (Fin (N + 1)) t) (i : LevelFourIndex (Fin (N + 1))) :
    levelFourUnboundedExponent e i = (e i).val :=
  congrFun ((Finsupp.linearEquivFunOnFinite ℕ ℕ _).apply_symm_apply (fun j => (e j).val)) i

/-- Embed an unrestricted monomial index in a finite box containing it. -/
def levelFourBoundedExponent {N t : ℕ} (e : LevelFourExponent N)
    (h : ∀ i, e i < 2 ^ t) : LevelFourExponents (Fin (N + 1)) t :=
  fun i => ⟨e i, h i⟩

@[simp] theorem levelFourUnboundedExponent_bounded {N t : ℕ}
    (e : LevelFourExponent N) (h : ∀ i, e i < 2 ^ t) :
    levelFourUnboundedExponent (levelFourBoundedExponent e h) = e := by
  ext i
  exact levelFourUnboundedExponent_apply _ _

@[simp] theorem levelFourBoundedExponent_unbounded {N t : ℕ}
    (e : LevelFourExponents (Fin (N + 1)) t)
    (h : ∀ i, levelFourUnboundedExponent e i < 2 ^ t) :
    levelFourBoundedExponent (levelFourUnboundedExponent e) h = e := by
  funext i
  exact Fin.ext (levelFourUnboundedExponent_apply e i)

theorem levelFourExponent_le_degree {N : ℕ} (e : LevelFourExponent N)
    (i : LevelFourIndex (Fin (N + 1))) : e i ≤ e.degree := by
  rw [Finsupp.degree_eq_sum]
  exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)

theorem levelFourExponent_fits_of_degree_le {N t : ℕ} (e : LevelFourExponent N)
    (h : e.degree ≤ t) : ∀ i, e i < 2 ^ t :=
  fun i => ((levelFourExponent_le_degree e i).trans h).trans_lt Nat.lt_two_pow_self

theorem levelFourExponent_degree_le_of_fits {N t : ℕ} (e : LevelFourExponent N)
    (h : ∀ i, e i < 2 ^ t) :
    e.degree ≤ Fintype.card (LevelFourIndex (Fin (N + 1))) * (2 ^ t - 1) := by
  rw [Finsupp.degree_eq_sum]
  calc
    _ ≤ ∑ _i : LevelFourIndex (Fin (N + 1)), (2 ^ t - 1) :=
      Finset.sum_le_sum (fun i _ => Nat.le_sub_one_of_lt (h i))
    _ = _ := by simp

/-- Read a monomial coefficient in the completed algebra. The degree
itself is a sufficiently deep level for every coordinate. -/
def completedLevelFourCoeff {N : ℕ} (x : LevelFourCompletion N) (e : LevelFourExponent N) : Bit :=
  (levelFourMonomialBasis N e.degree).repr
    (levelFourAlgebraProject (Fin (N + 1)) e.degree x)
    (levelFourBoundedExponent e (levelFourExponent_fits_of_degree_le e le_rfl))

theorem completedLevelFourCoeff_eq_repr {N t : ℕ} (x : LevelFourCompletion N)
    (e : LevelFourExponent N) (h : ∀ i, e i < 2 ^ t) :
    completedLevelFourCoeff x e =
      (levelFourMonomialBasis N t).repr (levelFourAlgebraProject (Fin (N + 1)) t x)
        (levelFourBoundedExponent e h) := by
  let proj := levelFourAlgebraProject (Fin (N + 1))
  let u := max e.degree t
  let hd : e.degree ≤ u := le_max_left _ _
  let ht : t ≤ u := le_max_right _ _
  let src := levelFourBoundedExponent e (levelFourExponent_fits_of_degree_le e le_rfl)
  let dst := levelFourBoundedExponent e h
  have lift_eq : liftLevelFourExponents hd src = liftLevelFourExponents ht dst :=
    funext fun _ => Fin.ext rfl
  change (levelFourMonomialBasis N e.degree).repr (proj e.degree x) src =
    (levelFourMonomialBasis N t).repr (proj t x) dst
  calc
    _ = (levelFourMonomialBasis N u).repr (proj u x) (liftLevelFourExponents hd src) := by
      rw [← levelFourAlgebraProject_reduce _ hd, levelFourAlgebraReduce_repr]
    _ = (levelFourMonomialBasis N u).repr (proj u x) (liftLevelFourExponents ht dst) :=
      congrArg _ lift_eq
    _ = _ := by rw [← levelFourAlgebraReduce_repr, levelFourAlgebraProject_reduce]

theorem completedLevelFourCoeff_unbounded {N t : ℕ} (x : LevelFourCompletion N)
    (e : LevelFourExponents (Fin (N + 1)) t) :
    completedLevelFourCoeff x (levelFourUnboundedExponent e) =
      (levelFourMonomialBasis N t).repr (levelFourAlgebraProject (Fin (N + 1)) t x) e := by
  have h (i : LevelFourIndex (Fin (N + 1))) :
      levelFourUnboundedExponent e i < 2 ^ t := by
    rw [levelFourUnboundedExponent_apply]
    exact (e i).isLt
  rw [completedLevelFourCoeff_eq_repr x _ h, levelFourBoundedExponent_unbounded]

@[simp] theorem completedLevelFourCoeff_zero {N : ℕ} (e : LevelFourExponent N) :
    completedLevelFourCoeff (0 : LevelFourCompletion N) e = 0 := by
  simp only [completedLevelFourCoeff, map_zero, Finsupp.zero_apply]

@[simp] theorem completedLevelFourCoeff_sub {N : ℕ} (x y : LevelFourCompletion N)
    (e : LevelFourExponent N) :
    completedLevelFourCoeff (x - y) e = completedLevelFourCoeff x e - completedLevelFourCoeff y e := by
  simp only [completedLevelFourCoeff, map_sub, Finsupp.sub_apply]

theorem levelFourCompletion_ext_projection {N : ℕ} {x y : LevelFourCompletion N}
    (h : ∀ t, levelFourAlgebraProject (Fin (N + 1)) t x =
      levelFourAlgebraProject (Fin (N + 1)) t y) : x = y :=
  Subtype.ext (funext h)

/-- A completed element is determined by its coefficients. -/
theorem completedLevelFourCoeff_ext {N : ℕ} {x y : LevelFourCompletion N}
    (h : ∀ e, completedLevelFourCoeff x e = completedLevelFourCoeff y e) : x = y := by
  apply levelFourCompletion_ext_projection
  intro t
  apply (levelFourMonomialBasis N t).repr.injective
  ext e
  simpa only [completedLevelFourCoeff_unbounded] using h (levelFourUnboundedExponent e)

private theorem levelFourMonomialBasis_repr_equivFun_symm (N t : ℕ)
    (f : LevelFourExponents (Fin (N + 1)) t → Bit) (e : LevelFourExponents (Fin (N + 1)) t) :
    (levelFourMonomialBasis N t).repr ((levelFourMonomialBasis N t).equivFun.symm f) e = f e := by
  simpa only [Module.Basis.equivFun_apply] using
    congrFun ((levelFourMonomialBasis N t).equivFun.apply_symm_apply f) e

/-- Assemble the compatible finite truncations of a coefficient function. -/
def completedLevelFourOfCoeffs (N : ℕ) (f : LevelFourExponent N → Bit) : LevelFourCompletion N := by
  let a (t : ℕ) := (levelFourMonomialBasis N t).equivFun.symm
    (fun e => f (levelFourUnboundedExponent e))
  refine ⟨a, fun s t h => ?_⟩
  apply (levelFourMonomialBasis N s).repr.injective
  ext e
  change (levelFourMonomialBasis N s).repr (levelFourAlgebraReduce s t h (a t)) e =
    (levelFourMonomialBasis N s).repr (a s) e
  rw [levelFourAlgebraReduce_repr]
  simp only [a, levelFourMonomialBasis_repr_equivFun_symm]
  apply congrArg f
  ext i
  simp only [levelFourUnboundedExponent_apply, liftLevelFourExponents, Fin.val_castLE]

@[simp] theorem completedLevelFourCoeff_ofCoeffs (N : ℕ) (f : LevelFourExponent N → Bit)
    (e : LevelFourExponent N) : completedLevelFourCoeff (completedLevelFourOfCoeffs N f) e = f e := by
  rw [completedLevelFourCoeff_eq_repr _ e (levelFourExponent_fits_of_degree_le e le_rfl)]
  change (levelFourMonomialBasis N e.degree).repr
    ((levelFourMonomialBasis N e.degree).equivFun.symm (fun a => f (levelFourUnboundedExponent a))) _ = _
  rw [levelFourMonomialBasis_repr_equivFun_symm, levelFourUnboundedExponent_bounded]

/-- A single ordered monomial in the completed algebra. -/
def completedLevelFourMonomial (N : ℕ) (e : LevelFourExponent N) : LevelFourCompletion N :=
  ⟨fun t => levelFourMonomial (Fin (N + 1)) t e, fun _ _ h => levelFourAlgebraReduce_monomial h _⟩

@[simp] theorem completedLevelFourMonomial_project (N t : ℕ) (e : LevelFourExponent N) :
    levelFourAlgebraProject (Fin (N + 1)) t (completedLevelFourMonomial N e) =
      levelFourMonomial (Fin (N + 1)) t e := rfl

theorem completedLevelFourMonomial_project_eq_zero_of_degree (N t : ℕ) (e : LevelFourExponent N)
    (h : Fintype.card (LevelFourIndex (Fin (N + 1))) * (2 ^ t - 1) < e.degree) :
    levelFourAlgebraProject (Fin (N + 1)) t (completedLevelFourMonomial N e) = 0 := by
  classical
  rw [completedLevelFourMonomial_project]
  by_cases hfit : ∀ i, e i < 2 ^ t
  · exact (h.not_ge (levelFourExponent_degree_le_of_fits e hfit)).elim
  · push Not at hfit
    obtain ⟨i, hi⟩ := hfit
    exact levelFourMonomial_eq_zero_of_exponent_ge _ e i hi

/-- The compatible algebra contains the limit of any sequence that
stabilizes at each finite level. -/
theorem exists_levelFourCompletion_of_eventually_project_eq (N : ℕ) (x : ℕ → LevelFourCompletion N)
    (h : ∀ t, ∃ k, ∀ n ≥ k, levelFourAlgebraProject (Fin (N + 1)) t (x n) =
      levelFourAlgebraProject (Fin (N + 1)) t (x k)) :
    ∃ y : LevelFourCompletion N, ∀ t, ∃ k, ∀ n ≥ k,
      levelFourAlgebraProject (Fin (N + 1)) t (x n) = levelFourAlgebraProject (Fin (N + 1)) t y := by
  let proj := levelFourAlgebraProject (Fin (N + 1))
  choose k hk using h
  let y : LevelFourCompletion N := ⟨fun t => proj t (x (k t)), by
    intro s t hst
    have he := levelFourAlgebraProject_reduce (Fin (N + 1)) hst (x (max (k s) (k t)))
    rw [hk t _ (le_max_right _ _), hk s _ (le_max_left _ _)] at he
    exact he⟩
  exact ⟨y, fun t => ⟨k t, hk t⟩⟩

end

end QLDPCEncoding.CongruenceSeed
