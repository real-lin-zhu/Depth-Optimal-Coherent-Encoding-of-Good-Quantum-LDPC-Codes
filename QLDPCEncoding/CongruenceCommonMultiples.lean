import QLDPCEncoding.CongruenceCompletedIdeals
import Mathlib.Algebra.Algebra.Opposite

/-!
# Common multiples in the completed congruence algebra

The ascending chain condition for left ideals forces any two nonzero
principal left ideals to intersect nontrivially. The algebra involution
induced by group inversion gives the same conclusion for right ideals.
-/

namespace QLDPCEncoding.CongruenceSeed

noncomputable section

private theorem exists_left_common_multiple_of_noetherian {R : Type*}
    [Ring R] [NoZeroDivisors R] [IsNoetherianRing R] {a b : R} (ha : a ≠ 0) (hb : b ≠ 0) :
    ∃ u v : R, u ≠ 0 ∧ v ≠ 0 ∧ u * a = v * b := by
  classical
  by_contra h
  let A := LinearMap.mulRight R a
  let B := LinearMap.mulRight R b
  have hA : Function.Injective A := by
    intro x y heq
    change x * a = y * a at heq
    apply sub_eq_zero.mp
    have hsub : (x - y) * a = 0 := by rw [sub_mul, heq, sub_self]
    exact (eq_zero_or_eq_zero_of_mul_eq_zero hsub).resolve_right ha
  have hdisjoint {w : R} (h₁ : w ∈ A.range) (h₂ : w ∈ B.range) : w = 0 := by
    by_contra hw
    obtain ⟨u, hu⟩ := h₁
    obtain ⟨v, hv⟩ := h₂
    have hu₀ : u ≠ 0 := fun hz => hw (hu.symm.trans (by rw [hz, map_zero]))
    have hv₀ : v ≠ 0 := fun hz => hw (hv.symm.trans (by rw [hz, map_zero]))
    exact h ⟨u, v, hu₀, hv₀, hu.trans hv.symm⟩
  let step (I : Submodule R R) := B.range ⊔ I.map A
  let chain (n : ℕ) : Submodule R R := Nat.rec ⊥ (fun _ I => step I) n
  have hmono : Monotone chain := by
    apply monotone_nat_of_le_succ
    intro n
    induction n with
    | zero => exact bot_le
    | succ n ih => exact sup_le_sup (le_refl B.range) (Submodule.map_mono ih)
  have hpower (n : ℕ) : A (b * a ^ n) = b * a ^ (n + 1) := by
    change (b * a ^ n) * a = b * a ^ (n + 1)
    rw [mul_assoc, ← pow_succ]
  have hmem (n : ℕ) : b * a ^ n ∈ chain (n + 1) := by
    induction n with
    | zero =>
      change b * a ^ 0 ∈ B.range ⊔ (chain 0).map A
      apply (le_sup_left : B.range ≤ _)
      exact ⟨1, by change 1 * b = b * a ^ 0; rw [one_mul, pow_zero, mul_one]⟩
    | succ n ih =>
      change b * a ^ (n + 1) ∈ B.range ⊔ (chain (n + 1)).map A
      exact (le_sup_right : (chain (n + 1)).map A ≤ _) ⟨b * a ^ n, ih, hpower n⟩
  have hnot (n : ℕ) : b * a ^ n ∉ chain n := by
    induction n with
    | zero =>
      intro hz
      change b * a ^ 0 ∈ (⊥ : Submodule R R) at hz
      rw [pow_zero, mul_one, Submodule.mem_bot] at hz
      exact hb hz
    | succ n ih =>
      intro hn
      change b * a ^ (n + 1) ∈ B.range ⊔ (chain n).map A at hn
      obtain ⟨u, hu, v, hv, huv⟩ := Submodule.mem_sup.mp hn
      obtain ⟨w, hw, rfl⟩ := hv
      have hdiff : u = b * a ^ (n + 1) - A w := by rw [← huv, add_sub_cancel_right]
      have hu₀ : u = 0 := hdisjoint (hdiff.symm ▸ A.range.sub_mem
        ⟨b * a ^ n, hpower n⟩ ⟨w, rfl⟩) hu
      have heq : A w = A (b * a ^ n) := by
        rw [hpower n]
        simpa only [hu₀, zero_add] using huv
      exact ih ((hA heq) ▸ hw)
  obtain ⟨n, hn⟩ := monotone_stabilizes_iff_noetherian.mpr
    (inferInstance : IsNoetherian R R) (⟨chain, hmono⟩ : ℕ →o Submodule R R)
  have heq : chain n = chain (n + 1) := hn (n + 1) (Nat.le_succ n)
  exact hnot n (heq.symm ▸ hmem n)

theorem completedLevelFour_exists_left_common_multiple {N : ℕ}
    {a b : LevelFourCompletion N} (ha : a ≠ 0) (hb : b ≠ 0) :
    ∃ u v : LevelFourCompletion N, u ≠ 0 ∧ v ≠ 0 ∧ u * a = v * b := by
  let _ : IsNoetherianRing (LevelFourCompletion N) := completedLevelFour_isNoetherianRing N
  let _ : NoZeroDivisors (LevelFourCompletion N) := {
    eq_zero_or_eq_zero_of_mul_eq_zero := by
      intro x y h
      by_cases hx : x = 0
      · exact Or.inl hx
      right
      by_contra hy
      obtain ⟨hn, _⟩ := completedLevelFourFirstExponent_mul hx hy
      exact hn h }
  exact exists_left_common_multiple_of_noetherian ha hb

section Reversal

variable {I : Type*} [Fintype I] [DecidableEq I]

private def levelFourReverseHom (t : ℕ) :
    MonoidAlgebra Bit (LevelFour I t) →ₐ[Bit] (MonoidAlgebra Bit (LevelFour I t))ᵐᵒᵖ :=
  MonoidAlgebra.lift Bit _ _ {
    toFun := fun g => MulOpposite.op (MonoidAlgebra.of Bit (LevelFour I t) g⁻¹)
    map_one' := by
      change MulOpposite.op (MonoidAlgebra.of Bit (LevelFour I t) ((1 : LevelFour I t)⁻¹)) =
        MulOpposite.op 1
      rw [inv_one, map_one]
    map_mul' g h := by simp only [mul_inv_rev, map_mul, MulOpposite.op_mul] }

private def levelFourReverse (t : ℕ) (x : MonoidAlgebra Bit (LevelFour I t)) :
    MonoidAlgebra Bit (LevelFour I t) :=
  MulOpposite.unop (levelFourReverseHom t x)

private theorem levelFourReverse_of (t : ℕ) (g : LevelFour I t) :
    levelFourReverse t (MonoidAlgebra.of Bit (LevelFour I t) g) =
      MonoidAlgebra.of Bit (LevelFour I t) g⁻¹ := by
  rw [levelFourReverse, levelFourReverseHom, MonoidAlgebra.lift_of]
  rfl

private theorem levelFourReverse_zero (t : ℕ) :
    levelFourReverse t (0 : MonoidAlgebra Bit (LevelFour I t)) = 0 := by
  simp only [levelFourReverse, map_zero, MulOpposite.unop_zero]

private theorem levelFourReverse_add (t : ℕ) (x y : MonoidAlgebra Bit (LevelFour I t)) :
    levelFourReverse t (x + y) = levelFourReverse t x + levelFourReverse t y := by
  simp only [levelFourReverse, map_add, MulOpposite.unop_add]

private theorem levelFourReverse_smul (t : ℕ) (c : Bit) (x : MonoidAlgebra Bit (LevelFour I t)) :
    levelFourReverse t (c • x) = c • levelFourReverse t x := by
  simp only [levelFourReverse, map_smul, MulOpposite.unop_smul]

private theorem levelFourReverse_mul (t : ℕ) (x y : MonoidAlgebra Bit (LevelFour I t)) :
    levelFourReverse t (x * y) = levelFourReverse t y * levelFourReverse t x := by
  simp only [levelFourReverse, map_mul, MulOpposite.unop_mul]

private theorem levelFourReverse_involutive (t : ℕ) (x : MonoidAlgebra Bit (LevelFour I t)) :
    levelFourReverse t (levelFourReverse t x) = x := by
  induction x using MonoidAlgebra.induction_on with
  | of g => simp only [levelFourReverse_of, inv_inv]
  | add x y hx hy => simp only [levelFourReverse_add, hx, hy]
  | smul c x hx => simp only [levelFourReverse_smul, hx]

private theorem levelFourReverse_reduce (s t : ℕ) (h : s ≤ t) (x : MonoidAlgebra Bit (LevelFour I t)) :
    levelFourAlgebraReduce s t h (levelFourReverse t x) =
      levelFourReverse s (levelFourAlgebraReduce s t h x) := by
  induction x using MonoidAlgebra.induction_on with
  | of g => simp only [levelFourReverse_of, levelFourAlgebraReduce_of, map_inv]
  | add x y hx hy => simp only [levelFourReverse_add, map_add, hx, hy]
  | smul c x hx => simp only [levelFourReverse_smul, map_smul, hx]

end Reversal

/-- Reverse group elements in every finite quotient of a completed series. -/
def completedLevelFourReverse {N : ℕ} (x : LevelFourCompletion N) : LevelFourCompletion N :=
  ⟨fun t => levelFourReverse t (levelFourAlgebraProject (Fin (N + 1)) t x), fun s t h => by
    rw [levelFourReverse_reduce, levelFourAlgebraProject_reduce]⟩

theorem completedLevelFourReverse_zero (N : ℕ) :
    completedLevelFourReverse (0 : LevelFourCompletion N) = 0 := by
  apply levelFourCompletion_ext_projection
  intro t
  change levelFourReverse t (levelFourAlgebraProject (Fin (N + 1)) t 0) = _
  simp only [map_zero, levelFourReverse_zero]

theorem completedLevelFourReverse_mul {N : ℕ} (x y : LevelFourCompletion N) :
    completedLevelFourReverse (x * y) = completedLevelFourReverse y * completedLevelFourReverse x := by
  apply levelFourCompletion_ext_projection
  intro t
  let proj := levelFourAlgebraProject (Fin (N + 1)) t
  change levelFourReverse t (proj (x * y)) = proj (completedLevelFourReverse y * completedLevelFourReverse x)
  rw [map_mul, map_mul]
  exact levelFourReverse_mul t _ _

theorem completedLevelFourReverse_involutive {N : ℕ} (x : LevelFourCompletion N) :
    completedLevelFourReverse (completedLevelFourReverse x) = x := by
  apply levelFourCompletion_ext_projection
  intro t
  exact levelFourReverse_involutive t _

theorem completedLevelFour_exists_right_common_multiple {N : ℕ}
    {a b : LevelFourCompletion N} (ha : a ≠ 0) (hb : b ≠ 0) :
    ∃ u v : LevelFourCompletion N, u ≠ 0 ∧ v ≠ 0 ∧ a * u = b * v := by
  let reverse := completedLevelFourReverse (N := N)
  have hne {x : LevelFourCompletion N} (hx : x ≠ 0) : reverse x ≠ 0 := by
    intro h
    have hr := congrArg reverse h
    change completedLevelFourReverse (completedLevelFourReverse x) =
      completedLevelFourReverse (0 : LevelFourCompletion N) at hr
    rw [completedLevelFourReverse_involutive, completedLevelFourReverse_zero] at hr
    exact hx hr
  obtain ⟨u, v, hu, hv, he⟩ :=
    completedLevelFour_exists_left_common_multiple (hne ha) (hne hb)
  refine ⟨reverse u, reverse v, hne hu, hne hv, ?_⟩
  simpa only [reverse, completedLevelFourReverse_mul, completedLevelFourReverse_involutive] using
    congrArg reverse he

end

end QLDPCEncoding.CongruenceSeed
