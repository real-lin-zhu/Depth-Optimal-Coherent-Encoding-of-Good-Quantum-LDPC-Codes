import QLDPCEncoding.CongruencePivotRank
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Rank approximation over the completed congruence algebra

Split off one nonzero pivot at a time. The error from a fixed number of
scalings remains on the scalar defect scale, and the number of pivots
is the leading rank coefficient.
-/

namespace QLDPCEncoding.CongruenceSeed

noncomputable section

private def splitPivotIndex {n : ℕ} (i : Fin (n + 1)) : Fin (n + 1) ≃ Unit ⊕ Fin n :=
  (finSuccEquiv' i).trans
    { toFun := fun a => a.elim (Sum.inl ()) Sum.inr
      invFun := Sum.elim (fun _ => none) some
      left_inv := fun a => by cases a <;> rfl
      right_inv := fun a => by
        cases a with
        | inl u => cases u; rfl
        | inr _ => rfl }

private theorem splitPivotIndex_symm_inl {n : ℕ} (i : Fin (n + 1)) :
    (splitPivotIndex i).symm (Sum.inl ()) = i := rfl

theorem levelFourMatrixRank_reindex {N : ℕ} {I J I' J' : Type*} [Fintype J] [Fintype J']
    (t : ℕ) (e : I ≃ I') (f : J ≃ J') (M : Matrix I J (LevelFourCompletion N)) :
    levelFourMatrixRank t (Matrix.reindex e f M) = levelFourMatrixRank t M := by
  let ρ := levelFourAlgebraProject (Fin (N + 1)) t
  change matrixRegularRank (Matrix.reindex e f (M.map ρ)) = matrixRegularRank (M.map ρ)
  exact matrixRegularRank_reindex e f _

@[simp] theorem levelFourMatrixRank_zero {N : ℕ} {I J : Type*} [Fintype J] (t : ℕ) :
    levelFourMatrixRank t (0 : Matrix I J (LevelFourCompletion N)) = 0 := by
  let ρ := levelFourAlgebraProject (Fin (N + 1)) t
  change matrixRegularRank ((0 : Matrix I J (LevelFourCompletion N)).map ρ) = 0
  rw [Matrix.map_zero _ (map_zero ρ), matrixRegularRank_zero]

theorem levelFourMatrixRank_pow_succ_le {N n : ℕ} (t : ℕ)
    (M : Matrix (Fin n) (Fin n) (LevelFourCompletion N)) (j : ℕ) :
    levelFourMatrixRank t (M ^ (j + 1)) ≤ levelFourMatrixRank t (M ^ j) := by
  let ρ : Matrix (Fin n) (Fin n) (LevelFourCompletion N) →+*
      Matrix (Fin n) (Fin n) (MonoidAlgebra Bit (LevelFour (Fin (N + 1)) t)) :=
    (levelFourAlgebraProject (Fin (N + 1)) t).toRingHom.mapMatrix
  change matrixRegularRank (ρ (M ^ (j + 1))) ≤ matrixRegularRank (ρ (M ^ j))
  rw [pow_succ M j, map_mul]
  exact (matrixRegularRank_mul_le _ _).1

set_option maxHeartbeats 800000 in
/-- The finite ranks of a fixed completed matrix have an integral
leading coefficient. A matrix with leading coefficient zero is the
zero matrix. The error in both directions is bounded uniformly by
a constant times the scalar defect scale. -/
theorem exists_levelFourMatrixRank_approx (N n : ℕ) (M : Matrix (Fin n) (Fin n) (LevelFourCompletion N)) :
    ∃ s C T : ℕ, s ≤ n ∧ (s = 0 ↔ M = 0) ∧ ∀ t ≥ T,
      let rank := levelFourMatrixRank t M
      let dim := (2 ^ t) ^ ((N + 1) ^ 2 - 1)
      let error := (2 ^ t) ^ (((N + 1) ^ 2 - 1) - 1)
      s * dim ≤ rank + C * error ∧ rank ≤ s * dim + C * error := by
  classical
  induction n with
  | zero =>
    have h : M = 0 := Matrix.ext fun i _ => Fin.elim0 i
    subst M
    exact ⟨0, 0, 0, le_rfl, by simp, fun _ _ => by simp⟩
  | succ n ih =>
    by_cases hM : M = 0
    · subst M
      exact ⟨0, 0, 0, Nat.zero_le _, by simp, fun _ _ => by simp⟩
    have hp : ∃ i j, M i j ≠ 0 := by
      by_contra! h
      exact hM (Matrix.ext h)
    obtain ⟨i, j, hp⟩ := hp
    let e := splitPivotIndex i
    let f := splitPivotIndex j
    let B := Matrix.reindex e f M
    let a := M i j
    let b := Matrix.toBlocks₁₂ B
    let c := Matrix.toBlocks₂₁ B
    let d := Matrix.toBlocks₂₂ B
    have ha : Matrix.toBlocks₁₁ B = MatrixPivot.singleton a := by
      apply Matrix.ext
      rintro ⟨⟩ ⟨⟩
      rfl
    have hB : Matrix.fromBlocks (MatrixPivot.singleton a) b c d = B := by
      rw [← ha]
      exact Matrix.fromBlocks_toBlocks B
    obtain ⟨core, Cp, Tp, hPivot⟩ := exists_eventually_pivot_rank_bounds hp b c d
    obtain ⟨s, Cc, Tc, hs, _, hCore⟩ := ih core
    refine ⟨s + 1, Cc + Cp, max Tc Tp, Nat.succ_le_succ hs, ?_, ?_⟩
    · exact ⟨fun h => (Nat.succ_ne_zero s h).elim, fun h => (hM h).elim⟩
    intro t ht
    have hcore := hCore t ((le_max_left Tc Tp).trans ht)
    have hstep := hPivot t ((le_max_right Tc Tp).trans ht)
    dsimp only at hcore hstep ⊢
    rw [hB, levelFourAlgebra_finrank] at hstep
    have hrank : levelFourMatrixRank t B = levelFourMatrixRank t M :=
      levelFourMatrixRank_reindex t e f M
    rw [hrank] at hstep
    simp only [Nat.add_mul, Nat.one_mul]
    omega

set_option maxHeartbeats 1000000 in
/-- A nonnilpotent completed residual has two consecutive fixed powers
with a common positive leading rank. At those powers the first rank
is proportional to the quotient dimension and the first drop is on
the scalar defect scale. -/
theorem exists_levelFour_fixed_power_rank_bounds {N n : ℕ} (hN : 0 < N)
    (M : Matrix (Fin n) (Fin n) (LevelFourCompletion N)) (hM : ∀ j : ℕ, M ^ j ≠ 0) :
    ∃ a B T : ℕ, 0 < B ∧ ∀ t ≥ T,
      (2 ^ t) ^ ((N + 1) ^ 2 - 1) ≤ 2 * levelFourMatrixRank t (M ^ a) ∧
        levelFourMatrixRank t (M ^ a) - levelFourMatrixRank t (M ^ (a + 1)) ≤
          B * (2 ^ t) ^ (((N + 1) ^ 2 - 1) - 1) := by
  classical
  choose s C T hs hzero hApprox using fun j : ℕ => exists_levelFourMatrixRank_approx N n (M ^ j)
  let b := (N + 1) ^ 2 - 1
  let dim (t : ℕ) := ((2 : ℕ) ^ t) ^ b
  let error (t : ℕ) := ((2 : ℕ) ^ t) ^ (b - 1)
  let r (t j : ℕ) := levelFourMatrixRank t (M ^ j)
  have hb : 1 ≤ b := by
    have h := Nat.pow_le_pow_left (by omega : 2 ≤ N + 1) 2
    change 4 ≤ (N + 1) ^ 2 at h
    dsimp only [b]
    omega
  have hd (t : ℕ) : dim t = 2 ^ t * error t := by
    change ((2 : ℕ) ^ t) ^ b = 2 ^ t * (2 ^ t) ^ (b - 1)
    rw [← pow_succ', Nat.sub_add_cancel hb]
  have hEstimate (j t : ℕ) (ht : T j ≤ t) :
      s j * dim t ≤ r t j + C j * error t ∧ r t j ≤ s j * dim t + C j * error t :=
    hApprox j t ht
  have hMono (j : ℕ) : s (j + 1) ≤ s j := by
    by_contra! h
    let t := max (max (T j) (T (j + 1))) (C j + C (j + 1))
    have hj : T j ≤ t := (le_max_left _ _).trans (le_max_left _ _)
    have hj' : T (j + 1) ≤ t := (le_max_right _ _).trans (le_max_left _ _)
    have hupper := (hEstimate j t hj).2
    have hlower := (hEstimate (j + 1) t hj').1
    have hr : r t (j + 1) ≤ r t j := levelFourMatrixRank_pow_succ_le t M j
    have hdim : (C j + C (j + 1)) * error t < dim t := by
      rw [hd]
      exact Nat.mul_lt_mul_of_pos_right ((le_max_right _ _).trans_lt Nat.lt_two_pow_self)
        (by dsimp only [error]; positivity)
    have hcoeff := Nat.mul_le_mul_right (dim t) (Nat.succ_le_of_lt h)
    rw [Nat.succ_mul] at hcoeff
    rw [Nat.add_mul] at hdim
    omega
  have hImage : ∃ k : ℕ, ∃ j : ℕ, s j = k := ⟨s 0, 0, rfl⟩
  obtain ⟨a, ha⟩ := Nat.find_spec hImage
  have hsame : s (a + 1) = s a :=
    (hMono a).antisymm (ha.trans_le (Nat.find_min' hImage ⟨a + 1, rfl⟩))
  have hsPos : 1 ≤ s a := Nat.pos_of_ne_zero fun h => hM a ((hzero a).mp h)
  refine ⟨a, C a + C (a + 1) + 1, max (max (T a) (T (a + 1))) (2 * C a),
    Nat.succ_pos _, fun t ht => ?_⟩
  have ht₁ : T a ≤ t := (le_max_left _ _).trans ((le_max_left _ _).trans ht)
  have ht₂ : T (a + 1) ≤ t := (le_max_right _ _).trans ((le_max_left _ _).trans ht)
  have ha₁ := (hEstimate a t ht₁).1
  have ha₂ := (hEstimate a t ht₁).2
  have ha₃ := (hEstimate (a + 1) t ht₂).1
  rw [hsame] at ha₃
  have hsize : dim t ≤ s a * dim t := by
    simpa only [Nat.one_mul] using Nat.mul_le_mul_right (dim t) hsPos
  have hlarge : 2 * (C a * error t) ≤ dim t := by
    rw [← Nat.mul_assoc, hd]
    exact Nat.mul_le_mul_right _ ((le_max_right _ _).trans (ht.trans Nat.lt_two_pow_self.le))
  change dim t ≤ 2 * r t a ∧
    r t a - r t (a + 1) ≤ (C a + C (a + 1) + 1) * error t
  simp only [Nat.add_mul, Nat.one_mul]
  omega

end

end QLDPCEncoding.CongruenceSeed
