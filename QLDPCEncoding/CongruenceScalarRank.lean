import QLDPCEncoding.CongruenceCompletedCoefficients
import QLDPCEncoding.CongruenceLevelFourFiltration
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Data.Finsupp.MonomialOrder.DegLex

/-!
# Scalar rank bounds on the level-four congruence tower

The degree-lexicographically first term of a product is the sum of the
first exponent vectors, as long as that sum fits the finite quotient.
This gives a uniform rank defect bound for multiplication by a
nonzero completed coefficient and rules out zero divisors.
-/

namespace QLDPCEncoding.CongruenceSeed

noncomputable section

private abbrev Index (N : ℕ) := LevelFourIndex (Fin (N + 1))
private abbrev Exponents (N t : ℕ) := LevelFourExponents (Fin (N + 1)) t
private abbrev AlgebraAt (N t : ℕ) := MonoidAlgebra Bit (LevelFour (Fin (N + 1)) t)

private def exponentOrder {N : ℕ} (e : Index N → ℕ) : DegLex (Index N →₀ ℕ) :=
  toDegLex ((Finsupp.linearEquivFunOnFinite ℕ ℕ (Index N)).symm e)

private theorem exponentOrder_injective (N : ℕ) : Function.Injective (exponentOrder (N := N)) :=
  toDegLex.injective.comp (Finsupp.linearEquivFunOnFinite ℕ ℕ (Index N)).symm.injective

private theorem exponentOrder_add {N : ℕ} (e f : Index N → ℕ) :
    exponentOrder (N := N) (fun i => e i + f i) = exponentOrder e + exponentOrder f := by
  change exponentOrder (N := N) (e + f) = exponentOrder e + exponentOrder f
  simp only [exponentOrder, map_add, toDegLex_add]

private theorem exponentOrder_degree {N : ℕ} (e : Index N → ℕ) :
    (ofDegLex (exponentOrder (N := N) e)).degree = ∑ i, e i := by
  let f := Finsupp.linearEquivFunOnFinite ℕ ℕ (Index N)
  change (f.symm e).degree = _
  rw [Finsupp.degree_eq_sum]
  exact Finset.sum_congr rfl fun i _ => congrFun (f.apply_symm_apply e) i

private def boxOrder {N t : ℕ} (e : Exponents N t) : DegLex (Index N →₀ ℕ) :=
  exponentOrder (N := N) (fun i => (e i).val)

private theorem boxOrder_injective (N t : ℕ) : Function.Injective (boxOrder (N := N) (t := t)) :=
  fun _ _ h => funext fun i => Fin.ext (congrFun (exponentOrder_injective N h) i)

private theorem boxDegree_le_of_order_le {N t : ℕ} {e f : Exponents N t}
    (h : boxOrder e ≤ boxOrder f) : (∑ i, (e i).val) ≤ ∑ i, (f i).val := by
  simpa only [boxOrder, exponentOrder_degree] using Finsupp.DegLex.monotone_degree h

private theorem exists_first_monomial {N t : ℕ} {x : AlgebraAt N t} (hx : x ≠ 0) :
    ∃ e : Exponents N t, (levelFourMonomialBasis N t).repr x e ≠ 0 ∧
      ∀ f : Exponents N t, (levelFourMonomialBasis N t).repr x f ≠ 0 → boxOrder e ≤ boxOrder f := by
  classical
  let b := levelFourMonomialBasis N t
  let S := Finset.univ.filter (fun e : Exponents N t => b.repr x e ≠ 0)
  have hne : S.Nonempty := by
    by_contra h
    apply hx
    apply b.repr.injective
    ext e
    by_contra hcoeff
    apply h
    exact ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using hcoeff⟩⟩
  obtain ⟨e, he, hmin⟩ := Finset.exists_min_image S boxOrder hne
  exact ⟨e, (Finset.mem_filter.mp he).2, fun f hf =>
    hmin f (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hf⟩)⟩

private theorem levelFourMonomial_repr (N t : ℕ) (e : Index N → ℕ) (f : Exponents N t) :
    (levelFourMonomialBasis N t).repr (levelFourMonomial (Fin (N + 1)) t e) f =
      if e = (fun i => (f i).val) then 1 else 0 := by
  classical
  by_cases hfit : ∀ i, e i < 2 ^ t
  · let d : Exponents N t := fun i => ⟨e i, hfit i⟩
    rw [← show levelFourMonomialBasis N t d = levelFourMonomial (Fin (N + 1)) t e from
      levelFourMonomialBasis_apply N t d, Module.Basis.repr_self]
    have he : d = f ↔ e = (fun i => (f i).val) :=
      ⟨fun h => funext fun i => congrArg Fin.val (congrFun h i),
        fun h => funext fun i => Fin.ext (congrFun h i)⟩
    simp only [Finsupp.single_apply, he]
  · push Not at hfit
    obtain ⟨i, hi⟩ := hfit
    have hne : e ≠ (fun j => (f j).val) := by
      intro he
      have h := (f i).isLt
      rw [← show e i = (f i).val from congrFun he i] at h
      exact (not_lt_of_ge hi) h
    rw [levelFourMonomial_eq_zero_of_exponent_ge _ e i hi, map_zero, Finsupp.zero_apply, if_neg hne]

private theorem levelFourBasis_mul_repr (N t : ℕ) (e f k : Exponents N t)
    (hk : (∑ i, (k i).val) ≤ (∑ i, (e i).val) + (∑ i, (f i).val)) :
    let b := levelFourMonomialBasis N t
    b.repr (b e * b f) k =
      if (fun i => (e i).val + (f i).val) = (fun i => (k i).val) then 1 else 0 := by
  let b := levelFourMonomialBasis N t
  let I := Fin (N + 1)
  let E := fun i => (e i).val
  let F := fun i => (f i).val
  have hdiff := levelFourMonomial_mul_sub_mem N t E F
  have hzero := (levelFour_mem_augmentation_pow_iff N t _ _).mp hdiff k (Nat.lt_succ_of_le hk)
  have heq := sub_eq_zero.mp (by simpa only [map_sub, Finsupp.sub_apply] using hzero :
    b.repr (levelFourMonomial I t E * levelFourMonomial I t F) k -
      b.repr (levelFourMonomial I t (fun i => E i + F i)) k = 0)
  change b.repr (b e * b f) k = _
  rw [levelFourMonomialBasis_apply, levelFourMonomialBasis_apply]
  exact heq.trans (levelFourMonomial_repr N t (fun i => E i + F i) k)

/-- At or below the sum of the two first exponents, the only
possible nonzero product coefficient is at that sum. -/
theorem levelFour_mul_coeff_of_degLex_le {N t : ℕ}
    {x y : MonoidAlgebra Bit (LevelFour (Fin (N + 1)) t)}
    {a c k : LevelFourExponents (Fin (N + 1)) t}
    (ha : (levelFourMonomialBasis N t).repr x a ≠ 0)
    (hc : (levelFourMonomialBasis N t).repr y c ≠ 0)
    (haMin : ∀ e : LevelFourExponents (Fin (N + 1)) t, (levelFourMonomialBasis N t).repr x e ≠ 0 →
      toDegLex (levelFourUnboundedExponent a) ≤ toDegLex (levelFourUnboundedExponent e))
    (hcMin : ∀ f : LevelFourExponents (Fin (N + 1)) t, (levelFourMonomialBasis N t).repr y f ≠ 0 →
      toDegLex (levelFourUnboundedExponent c) ≤ toDegLex (levelFourUnboundedExponent f))
    (hk : toDegLex (levelFourUnboundedExponent k) ≤
      toDegLex (levelFourUnboundedExponent a) + toDegLex (levelFourUnboundedExponent c)) :
    (levelFourMonomialBasis N t).repr (x * y) k =
      if levelFourUnboundedExponent a + levelFourUnboundedExponent c = levelFourUnboundedExponent k
        then 1 else 0 := by
  classical
  let b := levelFourMonomialBasis N t
  have horder : boxOrder k ≤ boxOrder a + boxOrder c := hk
  have hkdeg : (∑ i, (k i).val) ≤ (∑ i, (a i).val) + (∑ i, (c i).val) := by
    simpa only [ofDegLex_add, map_add, boxOrder, exponentOrder_degree] using
      Finsupp.DegLex.monotone_degree horder
  let term (e f : Exponents N t) := b.repr x e * b.repr y f * b.repr (b e * b f) k
  have hsum : b.repr (x * y) k = ∑ e, ∑ f, term e f := by
    have hx' := b.sum_repr x
    have hy' := b.sum_repr y
    calc
      _ = b.repr ((∑ e, b.repr x e • b e) * (∑ f, b.repr y f • b f)) k :=
        congrArg (fun z => b.repr z k) (congrArg₂ (· * ·) hx'.symm hy'.symm)
      _ = _ := by
        simp only [Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm, map_sum,
          Finsupp.finsetSum_apply, map_smul, Finsupp.smul_apply, smul_eq_mul, term, mul_assoc]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun e _ =>
          Finset.sum_congr rfl fun f _ => mul_left_comm (b.repr y f) (b.repr x e) _
  have hone : ∀ z : Bit, z ≠ 0 → z = 1 := by decide
  let equalExponent := levelFourUnboundedExponent a + levelFourUnboundedExponent c = levelFourUnboundedExponent k
  have hterm (e f : Exponents N t) : term e f = if e = a ∧ f = c ∧ equalExponent then 1 else 0 := by
    by_cases he : b.repr x e = 0
    · have hne : e ≠ a := fun h => ha (h ▸ he)
      simp only [term, he, zero_mul, hne, false_and, if_false]
    by_cases hf : b.repr y f = 0
    · have hne : f ≠ c := fun h => hc (h ▸ hf)
      simp only [term, hf, mul_zero, zero_mul, hne, false_and, and_false, if_false]
    have heOrd : boxOrder a ≤ boxOrder e := haMin e he
    have hfOrd : boxOrder c ≤ boxOrder f := hcMin f hf
    have hkLe := hkdeg.trans
      (Nat.add_le_add (boxDegree_le_of_order_le heOrd) (boxDegree_le_of_order_le hfOrd))
    have hEq : (fun i => (e i).val + (f i).val) = (fun i => (k i).val) ↔
        e = a ∧ f = c ∧ equalExponent := by
      constructor
      · intro h
        have ho := congrArg (exponentOrder (N := N)) h
        simp only [exponentOrder_add] at ho
        have hprod : boxOrder e + boxOrder f ≤ boxOrder a + boxOrder c := ho.le.trans horder
        have hea := boxOrder_injective N t <| le_antisymm
          (le_of_not_gt fun h' => (not_lt_of_ge hprod) (add_lt_add_of_lt_of_le h' hfOrd)) heOrd
        have hfc := boxOrder_injective N t <| le_antisymm
          (le_of_not_gt fun h' => (not_lt_of_ge hprod) (add_lt_add_of_le_of_lt heOrd h')) hfOrd
        refine ⟨hea, hfc, ?_⟩
        subst e
        subst f
        ext i
        simpa only [Finsupp.add_apply, levelFourUnboundedExponent_apply] using congrFun h i
      · rintro ⟨rfl, rfl, h⟩
        funext i
        simpa only [Finsupp.add_apply, levelFourUnboundedExponent_apply] using
          congrArg (fun e : LevelFourExponent N => e i) h
    dsimp only [term]
    rw [hone _ he, hone _ hf, one_mul, one_mul]
    exact (levelFourBasis_mul_repr N t e f k hkLe).trans
      (by simp only [hEq])
  rw [hsum]
  simp only [hterm, ite_and]
  simp [equalExponent]

private theorem levelFour_mul_first_coefficient {N t : ℕ} {x y : AlgebraAt N t}
    {a c : Exponents N t}
    (ha : (levelFourMonomialBasis N t).repr x a ≠ 0)
    (hc : (levelFourMonomialBasis N t).repr y c ≠ 0)
    (haMin : ∀ e : Exponents N t, (levelFourMonomialBasis N t).repr x e ≠ 0 → boxOrder a ≤ boxOrder e)
    (hcMin : ∀ f : Exponents N t, (levelFourMonomialBasis N t).repr y f ≠ 0 → boxOrder c ≤ boxOrder f)
    (hfit : ∀ i, (a i).val + (c i).val < 2 ^ t) :
    (levelFourMonomialBasis N t).repr (x * y) (fun i => ⟨(a i).val + (c i).val, hfit i⟩) = 1 := by
  let k : Exponents N t := fun i => ⟨(a i).val + (c i).val, hfit i⟩
  have hEq : levelFourUnboundedExponent a + levelFourUnboundedExponent c = levelFourUnboundedExponent k := by
    ext i
    simp only [Finsupp.add_apply, levelFourUnboundedExponent_apply, k]
  have hk : toDegLex (levelFourUnboundedExponent k) ≤
      toDegLex (levelFourUnboundedExponent a) + toDegLex (levelFourUnboundedExponent c) := by
    rw [← toDegLex_add, hEq]
  change (levelFourMonomialBasis N t).repr (x * y) k = 1
  rw [levelFour_mul_coeff_of_degLex_le ha hc (fun e h => haMin e h) (fun f h => hcMin f h) hk, if_pos hEq]

/-- A scalar with a nonzero monomial coefficient of degree `d` has
left and right multiplication rank at least `(2^t - d)^b`, where
`b = (N+1)^2 - 1`. Both maps are injective on the span of monomials
whose exponents are strictly less than `2^t - d`. -/
theorem levelFour_scalar_rank_ge (N t : ℕ)
    (x : MonoidAlgebra Bit (LevelFour (Fin (N + 1)) t)) (a : LevelFourExponents (Fin (N + 1)) t)
    (ha : (levelFourMonomialBasis N t).repr x a ≠ 0) :
    let lower := (2 ^ t - ∑ i, (a i).val) ^ ((N + 1) ^ 2 - 1)
    lower ≤ Module.finrank Bit (LinearMap.mulLeft Bit x).range ∧
      lower ≤ Module.finrank Bit (LinearMap.mulRight Bit x).range := by
  classical
  let b := levelFourMonomialBasis N t
  let size := 2 ^ t - ∑ i, (a i).val
  let extend (e : Index N → Fin size) : Exponents N t :=
    fun i => (e i).castLE (Nat.sub_le _ _)
  let S : Submodule Bit (AlgebraAt N t) :=
    Submodule.span Bit (Set.range (b ∘ extend))
  have hx : x ≠ 0 := fun h => ha (by simp [h])
  obtain ⟨a₀, ha₀, haMin⟩ := exists_first_monomial (N := N) (t := t) hx
  have hdegree := boxDegree_le_of_order_le (haMin a ha)
  have hsmall {y : AlgebraAt N t} (hy : y ∈ S) (c : Exponents N t)
      (hc : b.repr y c ≠ 0) (i : Index N) : (c i).val < size := by
    by_contra! hi
    let coord := (Finsupp.lapply c).comp b.repr.toLinearMap
    have hzero : S ≤ coord.ker := by
      apply Submodule.span_le.mpr
      rintro _ ⟨e, rfl⟩
      have he : extend e ≠ c := by
        intro h
        have hv := congrArg Fin.val (congrFun h i)
        exact (not_lt_of_ge hi) (hv ▸ (e i).isLt)
      change b.repr (b (extend e)) c = 0
      simp only [Module.Basis.repr_self, Finsupp.single_apply, if_neg he]
    exact hc (hzero hy)
  have hprod (y : AlgebraAt N t) (hy : y ∈ S) (hy0 : y ≠ 0) :
      x * y ≠ 0 ∧ y * x ≠ 0 := by
    obtain ⟨c, hc, hcMin⟩ := exists_first_monomial (N := N) (t := t) hy0
    have hfit (i : Index N) : (a₀ i).val + (c i).val < 2 ^ t := by
      have h₁ := (Finset.single_le_sum (f := fun j : Index N => (a₀ j).val)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans hdegree
      have h₂ := hsmall hy c hc i
      change (c i).val < 2 ^ t - ∑ j, (a j).val at h₂
      omega
    have hxy := levelFour_mul_first_coefficient ha₀ hc haMin hcMin hfit
    have hyx := levelFour_mul_first_coefficient hc ha₀ hcMin haMin
      (fun i => by simpa only [Nat.add_comm] using hfit i)
    exact ⟨fun hz => by simp [hz] at hxy, fun hz => by simp [hz] at hyx⟩
  have hdim : Module.finrank Bit S = size ^ ((N + 1) ^ 2 - 1) := by
    have hi : Function.Injective extend := by
      intro e f h
      funext i
      have hv := congrArg (fun d : Fin (2 ^ t) => d.val) (congrFun h i)
      exact Fin.ext hv
    simpa only [S, Fintype.card_fun, Fintype.card_fin, Index, LevelFourIndex, finrank_traceZero] using
      finrank_span_eq_card (b.linearIndependent.comp extend hi)
  have rankBound (f : AlgebraAt N t →ₗ[Bit] AlgebraAt N t)
      (hf : ∀ y : AlgebraAt N t, y ∈ S → y ≠ 0 → f y ≠ 0) :
      size ^ ((N + 1) ^ 2 - 1) ≤ Module.finrank Bit f.range := by
    let g := f.comp S.subtype
    have hg : Function.Injective g := by
      apply LinearMap.ker_eq_bot.mp
      apply le_antisymm _ bot_le
      intro y hy
      rw [Submodule.mem_bot]
      apply Subtype.ext
      by_contra hne
      exact hf y.1 y.2 hne hy
    calc
      _ = Module.finrank Bit S := hdim.symm
      _ = Module.finrank Bit g.range := (LinearMap.finrank_range_of_inj hg).symm
      _ ≤ _ := Submodule.finrank_mono (LinearMap.range_comp_le_range S.subtype f)
  exact ⟨rankBound (LinearMap.mulLeft Bit x) (fun y hy hy0 => (hprod y hy hy0).1),
    rankBound (LinearMap.mulRight Bit x) (fun y hy hy0 => (hprod y hy hy0).2)⟩

/-- The scalar rank bound holds with a single degree loss throughout
all sufficiently deep quotients of a nonzero completed coefficient. -/
theorem completedLevelFour_scalar_rank_ge (N : ℕ)
    (x : completedLevelFourAlgebra (Fin (N + 1))) (hx : x ≠ 0) :
    ∃ d T : ℕ, ∀ t ≥ T,
      let lower := (2 ^ t - d) ^ ((N + 1) ^ 2 - 1)
      let xₜ := levelFourAlgebraProject (Fin (N + 1)) t x
      lower ≤ Module.finrank Bit (LinearMap.mulLeft Bit xₜ).range ∧
        lower ≤ Module.finrank Bit (LinearMap.mulRight Bit xₜ).range := by
  let I := Fin (N + 1)
  have hnonzero : ∃ T, levelFourAlgebraProject I T x ≠ 0 := by
    by_contra! h
    apply hx
    apply Subtype.ext
    exact funext h
  obtain ⟨T, hT⟩ := hnonzero
  obtain ⟨a, ha, _⟩ := exists_first_monomial (N := N) (t := T) hT
  refine ⟨∑ i, (a i).val, T, fun t ht => ?_⟩
  have hc : (levelFourMonomialBasis N t).repr (levelFourAlgebraProject I t x)
      (liftLevelFourExponents ht a) ≠ 0 := by
    rw [← levelFourAlgebraReduce_repr, levelFourAlgebraProject_reduce]
    exact ha
  exact levelFour_scalar_rank_ge N t (levelFourAlgebraProject I t x) (liftLevelFourExponents ht a) hc

private theorem nat_pow_gap_le (m d p : ℕ) :
    m ^ p - (m - d) ^ p ≤ d * p * m ^ (p - 1) := by
  let r := m - d
  have hr : r ≤ m := Nat.sub_le _ _
  have hp : r ^ p ≤ m ^ p := Nat.pow_le_pow_left hr p
  have hrℤ : (r : ℤ) ≤ m := by exact_mod_cast hr
  have hpℤ : (r : ℤ) ^ p ≤ (m : ℤ) ^ p := by exact_mod_cast hp
  have hd : m - r ≤ d := by dsimp only [r]; omega
  have h := abs_pow_sub_pow_le (a := (m : ℤ)) (b := (r : ℤ)) (n := p)
  rw [abs_of_nonneg (sub_nonneg.mpr hpℤ), abs_of_nonneg (sub_nonneg.mpr hrℤ),
    abs_of_nonneg (Int.natCast_nonneg m), abs_of_nonneg (Int.natCast_nonneg r), max_eq_left hrℤ] at h
  have hcast : ((m ^ p - r ^ p : ℕ) : ℤ) ≤ (((m - r) * p * m ^ (p - 1) : ℕ) : ℤ) := by
    push_cast [hp, hr]
    exact h
  have hnat : m ^ p - r ^ p ≤ (m - r) * p * m ^ (p - 1) := by exact_mod_cast hcast
  exact hnat.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hd))

theorem levelFourAlgebra_finrank (N t : ℕ) :
    Module.finrank Bit (MonoidAlgebra Bit (LevelFour (Fin (N + 1)) t)) =
      (2 ^ t) ^ ((N + 1) ^ 2 - 1) := by
  classical
  rw [Module.finrank_eq_card_basis (levelFourMonomialBasis N t)]
  simp only [LevelFourExponents, LevelFourIndex, Fintype.card_fun, Fintype.card_fin, finrank_traceZero]

/-- A nonzero completed scalar loses at most a constant times
`(2^t)^(b-1)` dimensions in either multiplication map at every
sufficiently deep quotient. -/
theorem completedLevelFour_scalar_rank_defect (N : ℕ)
    (x : completedLevelFourAlgebra (Fin (N + 1))) (hx : x ≠ 0) :
    ∃ C T : ℕ, ∀ t ≥ T,
      let b := (N + 1) ^ 2 - 1
      let dim := Module.finrank Bit (MonoidAlgebra Bit (LevelFour (Fin (N + 1)) t))
      let xₜ := levelFourAlgebraProject (Fin (N + 1)) t x
      dim - Module.finrank Bit (LinearMap.mulLeft Bit xₜ).range ≤ C * (2 ^ t) ^ (b - 1) ∧
        dim - Module.finrank Bit (LinearMap.mulRight Bit xₜ).range ≤ C * (2 ^ t) ^ (b - 1) := by
  let b := (N + 1) ^ 2 - 1
  obtain ⟨d, T, h⟩ := completedLevelFour_scalar_rank_ge N x hx
  refine ⟨d * b, T, fun t ht => ?_⟩
  dsimp only
  rw [levelFourAlgebra_finrank]
  have hg := nat_pow_gap_le (2 ^ t) d b
  exact ⟨(Nat.sub_le_sub_left (h t ht).1 _).trans hg, (Nat.sub_le_sub_left (h t ht).2 _).trans hg⟩

/-- The completed level-four algebra has no zero divisors in positive
matrix dimension `N + 1 ≥ 2`. If a product were zero, the two
almost-full ranks in a sufficiently deep quotient would contradict
rank–nullity there. -/
theorem completedLevelFour_mul_ne_zero (N : ℕ) (hN : 0 < N)
    {x y : completedLevelFourAlgebra (Fin (N + 1))} (hx : x ≠ 0) (hy : y ≠ 0) : x * y ≠ 0 := by
  intro hxy
  let b := (N + 1) ^ 2 - 1
  have hb : 0 < b := by
    have hb' := Nat.pow_le_pow_left (by omega : 2 ≤ N + 1) 2
    dsimp only [b]
    norm_num at hb'
    omega
  obtain ⟨Cx, Tx, hCx⟩ := completedLevelFour_scalar_rank_defect N x hx
  obtain ⟨Cy, Ty, hCy⟩ := completedLevelFour_scalar_rank_defect N y hy
  let t := max (max Tx Ty) (Cx + Cy)
  let q := (2 : ℕ) ^ t
  let proj := levelFourAlgebraProject (Fin (N + 1)) t
  let Lx := LinearMap.mulLeft Bit (proj x)
  let Ly := LinearMap.mulLeft Bit (proj y)
  let dim := Module.finrank Bit (AlgebraAt N t)
  let rx := Module.finrank Bit Lx.range
  let ry := Module.finrank Bit Ly.range
  have hTx : Tx ≤ t := le_trans (le_max_left Tx Ty) (le_max_left _ _)
  have hTy : Ty ≤ t := le_trans (le_max_right Tx Ty) (le_max_left _ _)
  have hxLoss : dim - rx ≤ Cx * q ^ (b - 1) := (hCx t hTx).1
  have hyLoss : dim - ry ≤ Cy * q ^ (b - 1) := (hCy t hTy).1
  have hzero : proj x * proj y = 0 := by rw [← map_mul, hxy, map_zero]
  have hRange : Ly.range ≤ Lx.ker := by
    rintro _ ⟨u, rfl⟩
    change proj x * (proj y * u) = 0
    rw [← mul_assoc, hzero, zero_mul]
  have hsum : rx + ry ≤ dim :=
    (Nat.add_le_add_left (Submodule.finrank_mono hRange) _).trans_eq Lx.finrank_range_add_finrank_ker
  have hbound : dim ≤ (Cx + Cy) * q ^ (b - 1) := by
    have h := (Nat.add_le_add hxLoss hyLoss).trans_eq (Nat.add_mul Cx Cy _).symm
    omega
  have hq : Cx + Cy < q := (le_max_right _ _).trans_lt Nat.lt_two_pow_self
  have hlt : (Cx + Cy) * q ^ (b - 1) < dim := calc
    _ < q * q ^ (b - 1) := Nat.mul_lt_mul_of_pos_right hq (by dsimp only [q]; positivity)
    _ = q ^ b := by rw [← pow_succ', Nat.sub_add_cancel (Nat.succ_le_of_lt hb)]
    _ = _ := (levelFourAlgebra_finrank N t).symm
  exact hlt.not_ge hbound

end

end QLDPCEncoding.CongruenceSeed
