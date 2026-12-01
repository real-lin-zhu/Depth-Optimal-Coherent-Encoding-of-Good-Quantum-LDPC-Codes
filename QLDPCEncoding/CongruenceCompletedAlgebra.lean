import QLDPCEncoding.CongruenceLevelFourMonomials
import Mathlib.Algebra.Algebra.Pi

/-!
# The inverse limit of the level-four group algebras

The finite reductions preserve the compatible generators. In the
ordered monomial basis, a reduction keeps exactly the coefficients
whose exponents fit at the target level. This describes the
coefficient maps of the completed algebra.
-/

namespace QLDPCEncoding.CongruenceSeed

noncomputable section

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- Push group coefficients forward along a reduction of the
level-four congruence tower. -/
def levelFourAlgebraReduce (s t : ℕ) (h : s ≤ t) :
    MonoidAlgebra Bit (LevelFour I t) →ₐ[Bit] MonoidAlgebra Bit (LevelFour I s) :=
  MonoidAlgebra.mapDomainAlgHom Bit Bit (levelFourReduce s t h)

@[simp] theorem levelFourAlgebraReduce_of {s t : ℕ} (h : s ≤ t) (g : LevelFour I t) :
    levelFourAlgebraReduce s t h (MonoidAlgebra.of Bit (LevelFour I t) g) =
      MonoidAlgebra.of Bit (LevelFour I s) (levelFourReduce s t h g) :=
  MonoidAlgebra.mapDomain_single

theorem levelFourAlgebraReduce_apply_trans {s u t : ℕ} (hs : s ≤ u) (ht : u ≤ t)
    (x : MonoidAlgebra Bit (LevelFour I t)) :
    levelFourAlgebraReduce s u hs (levelFourAlgebraReduce u t ht x) =
      levelFourAlgebraReduce s t (hs.trans ht) x := by
  have he :
      (levelFourReduce (I := I) s u hs).comp (levelFourReduce u t ht) =
        levelFourReduce s t (hs.trans ht) :=
    MonoidHom.ext fun g => levelFourReduce_apply_trans s u t hs ht g
  change ((levelFourAlgebraReduce (I := I) s u hs).comp (levelFourAlgebraReduce u t ht)) x = _
  simp only [levelFourAlgebraReduce, ← MonoidAlgebra.mapDomainAlgHom_comp, he]

/-- The completed algebra of the level-four congruence subgroup, as
compatible coefficients in every finite quotient. -/
def completedLevelFourAlgebra (I : Type*) [Fintype I] [DecidableEq I] :
    Subalgebra Bit (∀ t : ℕ, MonoidAlgebra Bit (LevelFour I t)) where
  carrier := {x | ∀ s t (h : s ≤ t), levelFourAlgebraReduce s t h (x t) = x s}
  mul_mem' {x y} hx hy s t h := by
    change levelFourAlgebraReduce s t h (x t * y t) = x s * y s
    rw [map_mul, hx s t h, hy s t h]
  add_mem' {x y} hx hy s t h := by
    change levelFourAlgebraReduce s t h (x t + y t) = x s + y s
    rw [map_add, hx s t h, hy s t h]
  algebraMap_mem' a s t h := (levelFourAlgebraReduce (I := I) s t h).commutes a

/-- Project a compatible element to one finite group algebra. -/
def levelFourAlgebraProject (I : Type*) [Fintype I] [DecidableEq I] (t : ℕ) :
    completedLevelFourAlgebra I →ₐ[Bit] MonoidAlgebra Bit (LevelFour I t) :=
  (Pi.evalAlgHom Bit _ t).comp (completedLevelFourAlgebra I).val

theorem levelFourAlgebraProject_reduce (I : Type*) [Fintype I] [DecidableEq I]
    {s t : ℕ} (h : s ≤ t) (x : completedLevelFourAlgebra I) :
    levelFourAlgebraReduce s t h (levelFourAlgebraProject I t x) = levelFourAlgebraProject I s x :=
  x.2 s t h

section Monomials

variable [Nonempty I]

theorem levelFourAlgebraReduce_monomial {s t : ℕ} (h : s ≤ t) (e : LevelFourIndex I → ℕ) :
    levelFourAlgebraReduce s t h (levelFourMonomial I t e) = levelFourMonomial I s e := by
  simp only [levelFourMonomial, augmentationDifference, map_list_prod, List.map_ofFn,
    Function.comp_def, map_pow, map_sub, map_one, levelFourAlgebraReduce_of, levelFourGen_reduce]

/-- Extend a bounded exponent vector to a larger coordinate box. -/
def liftLevelFourExponents {s t : ℕ} (h : s ≤ t) (e : LevelFourExponents I s) :
    LevelFourExponents I t :=
  fun i => (e i).castLE (Nat.pow_le_pow_right (by decide : 1 ≤ 2) h)

theorem levelFourAlgebraReduce_monomialBasis (N : ℕ) {s t : ℕ} (h : s ≤ t)
    (e : LevelFourExponents (Fin (N + 1)) t) :
    levelFourAlgebraReduce s t h (levelFourMonomialBasis N t e) =
      if ∀ i, (e i).val < 2 ^ s then
        levelFourMonomialBasis N s (truncateLevelFourExponents _ s e)
      else 0 := by
  classical
  rw [levelFourMonomialBasis_apply, levelFourAlgebraReduce_monomial]
  split
  · rename_i hfit
    rw [levelFourMonomialBasis_apply]
    congr 1
    funext i
    exact (Nat.mod_eq_of_lt (hfit i)).symm
  · rename_i hlarge
    push Not at hlarge
    obtain ⟨i, hi⟩ := hlarge
    exact levelFourMonomial_eq_zero_of_exponent_ge _ (fun j => (e j).val) i hi

/-- A low monomial coefficient is unchanged by reducing the algebra. -/
theorem levelFourAlgebraReduce_repr (N : ℕ) {s t : ℕ} (h : s ≤ t)
    (x : MonoidAlgebra Bit (LevelFour (Fin (N + 1)) t))
    (e : LevelFourExponents (Fin (N + 1)) s) :
    (levelFourMonomialBasis N s).repr (levelFourAlgebraReduce s t h x) e =
      (levelFourMonomialBasis N t).repr x (liftLevelFourExponents h e) := by
  classical
  let b := levelFourMonomialBasis N t
  let a := levelFourMonomialBasis N s
  let low := (Finsupp.lapply e).comp (a.repr.toLinearMap.comp
    (levelFourAlgebraReduce s t h).toLinearMap)
  let high := (Finsupp.lapply (liftLevelFourExponents h e)).comp b.repr.toLinearMap
  suffices he : low = high from LinearMap.congr_fun he x
  apply b.ext
  intro d
  change a.repr (levelFourAlgebraReduce s t h (levelFourMonomialBasis N t d)) e = b.repr (b d) _
  rw [levelFourAlgebraReduce_monomialBasis, Module.Basis.repr_self]
  by_cases hfit : ∀ i, (d i).val < 2 ^ s
  · rw [if_pos hfit, Module.Basis.repr_self]
    have hEq : truncateLevelFourExponents (Fin (N + 1)) s d = e ↔ d = liftLevelFourExponents h e := by
      constructor <;> intro hd <;> funext i <;> apply Fin.ext
      · have hv := congrArg Fin.val (congrFun hd i)
        change (d i).val % 2 ^ s = (e i).val at hv
        rw [Nat.mod_eq_of_lt (hfit i)] at hv
        exact hv
      · have hv := congrArg Fin.val (congrFun hd i)
        change (d i).val % 2 ^ s = (e i).val
        rw [Nat.mod_eq_of_lt (hfit i)]
        exact hv
    simp only [Finsupp.single_apply, hEq]
  · have hne : d ≠ liftLevelFourExponents h e := by
      intro hd
      apply hfit
      rw [hd]
      exact fun i => (e i).isLt
    simp only [if_neg hfit, map_zero, Finsupp.zero_apply, Finsupp.single_apply, if_neg hne]

end Monomials

end

end QLDPCEncoding.CongruenceSeed
