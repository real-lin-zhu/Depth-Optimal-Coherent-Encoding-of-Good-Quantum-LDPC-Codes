import Mathlib.Data.ZMod.ValMinAbs
import Mathlib.Tactic

/-!
# Shears on congruence frequencies

On the small square of centered representatives, each of the two
opposite shears takes a horizontal frequency into the vertical
region. Their images are disjoint. Swapping coordinates gives the
same conclusion in the other direction.
-/

namespace QLDPCEncoding.CongruenceSeed

variable {m : ℕ}

/-- The action of an integral shear on a pair of frequencies. -/
def verticalFrequencyShear (a : ℤ) : Equiv.Perm (ZMod m × ZMod m) where
  toFun p := (p.1, p.2 + (a : ZMod m) * p.1)
  invFun p := (p.1, p.2 - (a : ZMod m) * p.1)
  left_inv := by rintro ⟨x, y⟩; simp
  right_inv := by rintro ⟨x, y⟩; simp

/-- The other shear is conjugate by the coordinate swap. -/
def horizontalFrequencyShear (a : ℤ) : Equiv.Perm (ZMod m × ZMod m) :=
  (Equiv.prodComm _ _).trans ((verticalFrequencyShear a).trans (Equiv.prodComm _ _))

/-- Both centered coordinates lie in the square of relative radius `1/16`. -/
def NearZeroFrequency (p : ZMod m × ZMod m) : Prop :=
  (16 : ℤ) * |p.1.valMinAbs| ≤ (m : ℤ) ∧ (16 : ℤ) * |p.2.valMinAbs| ≤ (m : ℤ)

def IsHorizontalFrequency (p : ZMod m × ZMod m) : Prop :=
  p.1 ≠ 0 ∧ |p.2.valMinAbs| ≤ |p.1.valMinAbs|

def IsVerticalFrequency (p : ZMod m × ZMod m) : Prop :=
  |p.1.valMinAbs| < |p.2.valMinAbs|

theorem horizontal_or_vertical_iff_ne_zero (p : ZMod m × ZMod m) :
    IsHorizontalFrequency p ∨ IsVerticalFrequency p ↔ p ≠ (0, 0) := by
  constructor
  · rintro (h | h) hp
    · exact h.1 (congrArg Prod.fst hp)
    · subst p
      exact (lt_irrefl _ h)
  · intro hp
    by_cases h : |p.2.valMinAbs| ≤ |p.1.valMinAbs|
    · left
      refine ⟨?_, h⟩
      intro hx
      rw [hx, ZMod.valMinAbs_zero, abs_zero] at h
      have hy : p.2.valMinAbs = 0 := abs_eq_zero.mp (le_antisymm h (abs_nonneg _))
      exact hp (Prod.ext hx ((ZMod.valMinAbs_eq_zero _).mp hy))
    · exact Or.inr (lt_of_not_ge h)

theorem horizontal_vertical_disjoint {p : ZMod m × ZMod m}
    (h : IsHorizontalFrequency p) (v : IsVerticalFrequency p) : False := not_lt_of_ge h.2 v

private theorem nearZero_swap {p : ZMod m × ZMod m} (h : NearZeroFrequency p) : NearZeroFrequency (p.2, p.1) :=
  ⟨h.2, h.1⟩

private theorem horizontal_swap_of_vertical {p : ZMod m × ZMod m} (h : IsVerticalFrequency p) :
    IsHorizontalFrequency (p.2, p.1) := by
  refine ⟨?_, h.le⟩
  intro hzero
  change p.2 = 0 at hzero
  change |p.1.valMinAbs| < |p.2.valMinAbs| at h
  rw [hzero, ZMod.valMinAbs_zero, abs_zero] at h
  exact (not_lt_of_ge (abs_nonneg _)) h

variable [NeZero m]

private theorem verticalShear_centered (a : ℤ) (ha : |a| ≤ 4) (p : ZMod m × ZMod m) (hp : NearZeroFrequency p) :
    ((verticalFrequencyShear a) p).2.valMinAbs = p.2.valMinAbs + a * p.1.valMinAbs := by
  apply (ZMod.valMinAbs_spec _ _).mpr
  refine ⟨?_, ?_⟩
  · change p.2 + (a : ZMod m) * p.1 = ((p.2.valMinAbs + a * p.1.valMinAbs : ℤ) : ZMod m)
    rw [Int.cast_add, Int.cast_mul, ZMod.coe_valMinAbs, ZMod.coe_valMinAbs]
  · have h : |p.2.valMinAbs + a * p.1.valMinAbs| ≤ |p.2.valMinAbs| + 4 * |p.1.valMinAbs| := by
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_right ha (abs_nonneg _))
    have hpos : (0 : ℤ) < m := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne m)
    obtain ⟨hx, hy⟩ := hp
    obtain ⟨hlo, hhi⟩ := abs_le.mp h
    refine ⟨?_, ?_⟩ <;> linarith only [hx, hy, hlo, hhi, hpos]

private theorem abs_lt_abs_shear {x y : ℤ} (hx : x ≠ 0) (hy : |y| ≤ |x|) :
    |x| < |y + 4 * x| ∧ |x| < |y + (-4) * x| := by
  obtain ⟨hlo, hhi⟩ := abs_le.mp hy
  rcases lt_or_gt_of_ne hx with hxneg | hxpos
  · rw [abs_of_neg hxneg] at hlo hhi ⊢
    rw [abs_of_neg (show y + 4 * x < 0 by omega), abs_of_nonneg (show 0 ≤ y + (-4) * x by omega)]
    exact ⟨by omega, by omega⟩
  · rw [abs_of_pos hxpos] at hlo hhi ⊢
    rw [abs_of_nonneg (show 0 ≤ y + 4 * x by omega), abs_of_neg (show y + (-4) * x < 0 by omega)]
    exact ⟨by omega, by omega⟩

/-- Both vertical shears take the small horizontal region into the
strict vertical region. -/
theorem verticalFrequencyShears_send_horizontal {p : ZMod m × ZMod m}
    (hp : NearZeroFrequency p) (hh : IsHorizontalFrequency p) :
    IsVerticalFrequency (verticalFrequencyShear 4 p) ∧ IsVerticalFrequency (verticalFrequencyShear (-4) p) := by
  have hx : p.1.valMinAbs ≠ 0 := fun h => hh.1 ((ZMod.valMinAbs_eq_zero _).mp h)
  have ⟨hpos, hneg⟩ := abs_lt_abs_shear hx hh.2
  constructor
  · change |p.1.valMinAbs| < |(verticalFrequencyShear 4 p).2.valMinAbs|
    rw [verticalShear_centered _ (by norm_num) p hp]
    exact hpos
  · change |p.1.valMinAbs| < |(verticalFrequencyShear (-4) p).2.valMinAbs|
    rw [verticalShear_centered _ (by norm_num) p hp]
    exact hneg

/-- The two vertical shear images of the small horizontal region are disjoint. -/
theorem verticalFrequencyShears_ne {p q : ZMod m × ZMod m}
    (hp : NearZeroFrequency p) (hq : NearZeroFrequency q)
    (hhp : IsHorizontalFrequency p) (hhq : IsHorizontalFrequency q) :
    verticalFrequencyShear 4 p ≠ verticalFrequencyShear (-4) q := by
  intro heq
  have hx := congrArg (fun z : ZMod m × ZMod m => z.1) heq
  change p.1 = q.1 at hx
  have hy := congrArg (fun z : ZMod m × ZMod m => z.2.valMinAbs) heq
  change (verticalFrequencyShear 4 p).2.valMinAbs = (verticalFrequencyShear (-4) q).2.valMinAbs at hy
  rw [verticalShear_centered _ (by norm_num) p hp, verticalShear_centered _ (by norm_num) q hq, ← hx] at hy
  have hx0 : p.1.valMinAbs ≠ 0 := fun h => hhp.1 ((ZMod.valMinAbs_eq_zero _).mp h)
  obtain ⟨hplo, hphi⟩ := abs_le.mp hhp.2
  have hqBound : |q.2.valMinAbs| ≤ |p.1.valMinAbs| := by rw [hx]; exact hhq.2
  obtain ⟨hqlo, hqhi⟩ := abs_le.mp hqBound
  rcases lt_or_gt_of_ne hx0 with hneg | hpos
  · rw [abs_of_neg hneg] at hplo hphi hqlo hqhi
    omega
  · rw [abs_of_pos hpos] at hplo hphi hqlo hqhi
    omega

/-- Both horizontal shears take the small vertical region into the
horizontal region. -/
theorem horizontalFrequencyShears_send_vertical {p : ZMod m × ZMod m}
    (hp : NearZeroFrequency p) (hv : IsVerticalFrequency p) :
    IsHorizontalFrequency (horizontalFrequencyShear 4 p) ∧ IsHorizontalFrequency (horizontalFrequencyShear (-4) p) := by
  obtain ⟨hpos, hneg⟩ := verticalFrequencyShears_send_horizontal (nearZero_swap hp) (horizontal_swap_of_vertical hv)
  exact ⟨horizontal_swap_of_vertical hpos, horizontal_swap_of_vertical hneg⟩

/-- The two horizontal shear images of the small vertical region are disjoint. -/
theorem horizontalFrequencyShears_ne {p q : ZMod m × ZMod m}
    (hp : NearZeroFrequency p) (hq : NearZeroFrequency q)
    (hvp : IsVerticalFrequency p) (hvq : IsVerticalFrequency q) :
    horizontalFrequencyShear 4 p ≠ horizontalFrequencyShear (-4) q := by
  intro heq
  have hy := congrArg (fun z : ZMod m × ZMod m => (z.2, z.1)) heq
  exact verticalFrequencyShears_ne (nearZero_swap hp) (nearZero_swap hq)
    (horizontal_swap_of_vertical hvp) (horizontal_swap_of_vertical hvq) hy

end QLDPCEncoding.CongruenceSeed
