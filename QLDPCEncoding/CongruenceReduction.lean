import QLDPCEncoding.CongruenceSeed
import Mathlib.GroupTheory.Index

/-!
# Surjective reduction between congruence levels

Lifting entries produces an invertible determinant because its
reduction is one. Rescaling one row corrects the determinant and
preserves the prescribed reduction.
-/

namespace QLDPCEncoding.CongruenceSeed

open Matrix

/-- Reduction from modulus `2^(t+1)` to `2^(s+1)`. -/
def reduceLevel (s t : ℕ) (h : s ≤ t) : Coeff t →+* Coeff s :=
  ZMod.castHom (pow_dvd_pow 2 (Nat.succ_le_succ h)) _

@[simp] theorem reduce_reduceLevel (s t : ℕ) (h : s ≤ t) (x : Coeff t) :
    reduce s (reduceLevel s t h x) = reduce t x := by
  rw [← ZMod.natCast_zmod_val x]
  simp only [map_natCast]

theorem reduceLevel_apply_trans (s u t : ℕ) (hs : s ≤ u) (hu : u ≤ t) (x : Coeff t) :
    reduceLevel s u hs (reduceLevel u t hu x) = reduceLevel s t (hs.trans hu) x := by
  rw [← ZMod.natCast_zmod_val x]
  simp only [map_natCast]

@[simp] theorem reduceLevel_self (t : ℕ) (x : Coeff t) : reduceLevel t t le_rfl x = x := by
  rw [← ZMod.natCast_zmod_val x, map_natCast]

theorem reduceLevel_eq_zero_iff (s t : ℕ) (h : s ≤ t) (x : Coeff t) :
    reduceLevel s t h x = 0 ↔ ∃ u : Coeff t, x = ((2 ^ (s + 1) : ℕ) : Coeff t) * u := by
  constructor
  · intro hx
    have he : (x.val : Coeff s) = 0 := by
      rw [← map_natCast (reduceLevel s t h), ZMod.natCast_zmod_val, hx]
    obtain ⟨u, hu⟩ := (ZMod.natCast_eq_zero_iff _ _).mp he
    refine ⟨u, ?_⟩
    rw [← Nat.cast_mul, ← hu, ZMod.natCast_zmod_val]
  · rintro ⟨u, rfl⟩
    rw [map_mul, map_natCast, ZMod.natCast_self, zero_mul]

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- Reduction takes determinant-one matrices onto the determinant-one
matrices at every smaller level. -/
theorem specialLinear_reduceLevel_surjective [Nonempty I] (s t : ℕ) (h : s ≤ t) :
    Function.Surjective (Matrix.SpecialLinearGroup.map (n := I) (reduceLevel s t h)) := by
  classical
  intro g
  let A : Matrix I I (Coeff t) := fun i j => ((g.1 i j).val : Coeff t)
  let r := reduceLevel s t h
  have hmat : r.mapMatrix A = g.1 := by
    apply Matrix.ext
    intro i j
    change r ((g.1 i j).val : Coeff t) = g.1 i j
    rw [map_natCast, ZMod.natCast_zmod_val]
  have hdet : r A.det = 1 := by rw [r.map_det, hmat, g.2]
  have hunit : IsUnit A.det := isUnit_of_reduce_eq_one (by
    rw [← reduce_reduceLevel s t h A.det]
    change reduce s (r A.det) = 1
    rw [hdet, map_one])
  have hinv : r A.det⁻¹ = 1 := by
    have hh := congrArg r (ZMod.inv_mul_of_unit A.det hunit)
    simpa only [map_mul, hdet, mul_one, map_one] using hh
  let i : I := Classical.choice inferInstance
  let A' := A.updateRow i (A.det⁻¹ • A i)
  have hdet' : A'.det = 1 := by
    change (A.updateRow i (A.det⁻¹ • A i)).det = 1
    rw [Matrix.det_updateRow_smul, Matrix.updateRow_eq_self, ZMod.inv_mul_of_unit A.det hunit]
  have hmat' : r.mapMatrix A' = g.1 := by
    apply Matrix.ext
    intro a b
    have hab := congr_fun (congr_fun hmat a) b
    change r (A a b) = g.1 a b at hab
    change r (A.updateRow i (A.det⁻¹ • A i) a b) = g.1 a b
    by_cases ha : a = i
    · subst a
      rw [Matrix.updateRow_self]
      change r (A.det⁻¹ * A i b) = g.1 i b
      rw [map_mul, hinv, one_mul, hab]
    · rw [Matrix.updateRow_ne ha, hab]
  exact ⟨⟨A', hdet'⟩, Subtype.ext hmat'⟩

private theorem reduceMap_comp (s t : ℕ) (h : s ≤ t) (A : Matrix I I (Coeff t)) :
    (reduce s).mapMatrix ((reduceLevel s t h).mapMatrix A) = (reduce t).mapMatrix A :=
  Matrix.ext fun i j => reduce_reduceLevel s t h (A i j)

/-- Reduction restricted to the level-two congruence kernels. -/
def reduceGroup (s t : ℕ) (h : s ≤ t) : Group I t →* Group I s where
  toFun g := ⟨Matrix.SpecialLinearGroup.map (reduceLevel s t h) g.1,
    (mem_seed_iff _).mpr ((reduceMap_comp s t h g.1.1).trans ((mem_seed_iff _).mp g.2))⟩
  map_one' := Subtype.ext (map_one _)
  map_mul' g k := Subtype.ext (map_mul _ g.1 k.1)

theorem reduceGroup_apply_trans (s u t : ℕ) (hs : s ≤ u) (hu : u ≤ t) (g : Group I t) :
    reduceGroup s u hs (reduceGroup u t hu g) = reduceGroup s t (hs.trans hu) g :=
  Subtype.ext (Subtype.ext (Matrix.ext fun i j => reduceLevel_apply_trans s u t hs hu (g.1.1 i j)))

theorem reduceGroup_surjective [Nonempty I] (s t : ℕ) (h : s ≤ t) :
    Function.Surjective (reduceGroup (I := I) s t h) := by
  intro g
  obtain ⟨A, hA⟩ := specialLinear_reduceLevel_surjective (I := I) s t h g.1
  have hmem : (reduce t).mapMatrix A.1 = 1 := by
    rw [← reduceMap_comp s t h A.1]
    change (reduce s).mapMatrix (Matrix.SpecialLinearGroup.map (reduceLevel s t h) A).1 = 1
    rw [hA]
    exact (mem_seed_iff _).mp g.2
  exact ⟨⟨A, (mem_seed_iff _).mpr hmem⟩, Subtype.ext hA⟩

/-- The reduction kernel has one digit for each missing level and
each free matrix entry. -/
theorem card_reduceGroup_ker (N s t : ℕ) (h : s ≤ t) :
    Nat.card (reduceGroup (I := Fin (N + 1)) s t h).ker = 2 ^ (((N + 1) ^ 2 - 1) * (t - s)) := by
  let r := reduceGroup (I := Fin (N + 1)) s t h
  let e := QuotientGroup.quotientKerEquivOfSurjective r (reduceGroup_surjective (I := Fin (N + 1)) s t h)
  have hcard := r.ker.card_mul_index
  rw [Subgroup.index_eq_card, Nat.card_congr e.toEquiv, card_group_fin_succ, card_group_fin_succ] at hcard
  let b := (N + 1) ^ 2 - 1
  change Nat.card r.ker * 2 ^ (b * s) = 2 ^ (b * t) at hcard
  have hsplit : b * t = b * (t - s) + b * s := by rw [← Nat.mul_add, Nat.sub_add_cancel h]
  rw [hsplit, pow_add (2 : ℕ) (b * (t - s)) (b * s)] at hcard
  exact mul_right_cancel₀ (pow_ne_zero _ (by decide : (2 : ℕ) ≠ 0)) hcard

end QLDPCEncoding.CongruenceSeed
