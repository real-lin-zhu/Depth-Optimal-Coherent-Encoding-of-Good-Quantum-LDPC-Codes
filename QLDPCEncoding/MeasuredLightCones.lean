import QLDPCEncoding.LightCone
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Counting light cones that reach retained outputs

An input can contribute to measurement spread only if its forward
cone reaches a retained output. The reverse traversal bounds the
number of such inputs independently of the number of ancillas.
-/

namespace QLDPCEncoding

variable {I : Type} [DecidableEq I]

def lightCone (layers : List (Equiv.Perm I)) (initial : Finset I) : Finset I :=
  layers.foldl (fun s p => growSupport p s) initial

private theorem disjoint_growSupport_iff (p : Equiv.Perm I) (s t : Finset I) :
    Disjoint (growSupport p s) t ↔ Disjoint s (growSupport p.symm t) := by
  simp only [growSupport, Finset.disjoint_left, Finset.mem_union, Finset.mem_image]
  constructor
  · intro h i hi hmem
    rcases hmem with hit | ⟨j, hj, hji⟩
    · exact h (Or.inl hi) hit
    · have hp : p i = j := by rw [← hji, Equiv.apply_symm_apply]
      exact h (Or.inr ⟨i, hi, hp⟩) hj
  · intro h i hmem hi
    rcases hmem with his | ⟨j, hj, hji⟩
    · exact h his (Or.inl hi)
    · have hp : p.symm i = j := by rw [← hji, Equiv.symm_apply_apply]
      exact h hj (Or.inr ⟨i, hi, hp⟩)

theorem disjoint_lightCone_iff (layers : List (Equiv.Perm I)) (s t : Finset I) :
    Disjoint (lightCone layers s) t ↔ Disjoint s (lightCone (layers.reverse.map Equiv.symm) t) := by
  induction layers generalizing s with
  | nil => rfl
  | cons p layers ih =>
    change Disjoint (lightCone layers (growSupport p s)) t ↔ _
    rw [ih, disjoint_growSupport_iff]
    simp [lightCone, List.reverse_cons, List.foldl_append]

variable [Fintype I]

/-- Every input with a cone reaching measured output lies in the
reverse cone of the measured set. -/
theorem measuredLightCones_card_le (layers : List (Equiv.Perm I)) (measured : Finset I) :
    (Finset.univ.filter fun i => ¬Disjoint (lightCone layers {i}) measured).card ≤
      2 ^ layers.length * measured.card := by
  classical
  have hset : (Finset.univ.filter fun i => ¬Disjoint (lightCone layers {i}) measured) =
      lightCone (layers.reverse.map Equiv.symm) measured := by
    ext i
    simp [disjoint_lightCone_iff, Finset.disjoint_singleton_left]
  rw [hset]
  simpa only [lightCone, List.length_map, List.length_reverse] using
    card_lightCone_le (layers.reverse.map Equiv.symm) measured

/-- The squared sizes of all measured parts of the forward cones
are bounded using the number of retained sites, even with extra wires. -/
theorem sum_measuredLightCones_sq_le (layers : List (Equiv.Perm I)) (measured : Finset I) :
    (∑ i : I, ((lightCone layers {i}) ∩ measured).card ^ 2) ≤ 2 ^ (3 * layers.length) * measured.card := by
  classical
  let active := Finset.univ.filter fun i => ¬Disjoint (lightCone layers {i}) measured
  have hsum : (∑ i : I, ((lightCone layers {i}) ∩ measured).card ^ 2) =
      ∑ i ∈ active, ((lightCone layers {i}) ∩ measured).card ^ 2 := by
    dsimp only [active]
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi : Disjoint (lightCone layers {i}) measured
    · simp [hi, Finset.disjoint_iff_inter_eq_empty.mp hi]
    · simp only [if_pos hi]
  have hcone (i : I) : ((lightCone layers {i}) ∩ measured).card ≤ 2 ^ layers.length := by
    exact (Finset.card_le_card Finset.inter_subset_left).trans
      (by simpa [lightCone] using card_lightCone_le layers ({i} : Finset I))
  rw [hsum]
  calc
    _ ≤ ∑ _i ∈ active, (2 ^ layers.length : ℕ) ^ 2 := Finset.sum_le_sum fun i _ => Nat.pow_le_pow_left (hcone i) 2
    _ = active.card * (2 ^ layers.length : ℕ) ^ 2 := Finset.sum_const_nat fun _ _ => rfl
    _ ≤ (2 ^ layers.length * measured.card) * (2 ^ layers.length : ℕ) ^ 2 :=
      Nat.mul_le_mul_right _ (measuredLightCones_card_le layers measured)
    _ = _ := by
      rw [mul_comm 3, pow_mul, show (3 : ℕ) = 1 + 2 from rfl, pow_add, pow_one]
      ac_rfl

end QLDPCEncoding
