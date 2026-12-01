import QLDPCEncoding.CongruenceMatrixRank

/-!
# Rank error in one congruence pivot reduction

After finite reduction, the shears preserve rank and each diagonal
scaling loses at most the sum of its scalar kernel dimensions.
The resulting rank estimate charges the pivot and the rank of a
single completed core.
-/

namespace QLDPCEncoding.CongruenceSeed

noncomputable section

variable {I J : Type*}

/-- Rank of the action of a completed matrix after one finite reduction. -/
def levelFourMatrixRank {N : ℕ} [Fintype J] (t : ℕ)
    (M : Matrix I J (LevelFourCompletion N)) : ℕ :=
  matrixRegularRank (M.map (levelFourAlgebraProject (Fin (N + 1)) t))

private theorem exists_eventually_scale_ker_le {N : ℕ} [Fintype I] [DecidableEq I]
    (u : I → LevelFourCompletion N) (hu : ∀ i, u i ≠ 0) :
    ∃ C T : ℕ, ∀ t ≥ T,
      Module.finrank Bit (matrixRegularAction
        ((MatrixPivot.scale u).map (levelFourAlgebraProject (Fin (N + 1)) t))).ker ≤
        C * (2 ^ t) ^ (((N + 1) ^ 2 - 1) - 1) := by
  classical
  choose C T h using fun i => completedLevelFour_scalar_rank_defect N (u i) (hu i)
  refine ⟨∑ i, C i, Finset.univ.sup T, fun t ht => ?_⟩
  let ρ := levelFourAlgebraProject (Fin (N + 1)) t
  let loss := (2 ^ t) ^ (((N + 1) ^ 2 - 1) - 1)
  have h₁ : LinearMap.mulLeft Bit (ρ 1) = LinearMap.id := by
    rw [map_one]
    exact LinearMap.ext fun x => one_mul x
  have h₀ : Module.finrank Bit (LinearMap.mulLeft Bit (ρ 1)).ker = 0 := by
    rw [h₁, LinearMap.ker_id, finrank_bot]
  rw [MatrixPivot.scale, Matrix.diagonal_map (map_zero ρ), matrixRegularKer_finrank_diagonal,
    Fintype.sum_sum_type]
  change (∑ _ : Unit, Module.finrank Bit (LinearMap.mulLeft Bit (ρ 1)).ker) +
      (∑ i, Module.finrank Bit (LinearMap.mulLeft Bit (ρ (u i))).ker) ≤ (∑ i, C i) * loss
  simp only [h₀, Finset.sum_const_zero, zero_add, Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i _
  have hti : T i ≤ t := (Finset.le_sup (Finset.mem_univ i)).trans ht
  have hk := (LinearMap.mulLeft Bit (ρ (u i))).finrank_range_add_finrank_ker
  have hd := (h i t hti).1
  change _ - Module.finrank Bit (LinearMap.mulLeft Bit (ρ (u i))).range ≤ C i * loss at hd
  omega

set_option maxHeartbeats 1000000 in
/-- The finite rank of a split matrix with a nonzero pivot differs from
the quotient dimension plus the rank of its completed core by at most
a constant times the scalar defect scale. -/
theorem exists_eventually_pivot_rank_bounds {N : ℕ} [Fintype I] [DecidableEq I]
    {a : LevelFourCompletion N} (ha : a ≠ 0) (b : Matrix Unit I (LevelFourCompletion N))
    (c : Matrix I Unit (LevelFourCompletion N)) (d : Matrix I I (LevelFourCompletion N)) :
    ∃ (core : Matrix I I (LevelFourCompletion N)) (C T : ℕ), ∀ t ≥ T,
      let full := levelFourMatrixRank t (Matrix.fromBlocks (MatrixPivot.singleton a) b c d)
      let split := Module.finrank Bit (MonoidAlgebra Bit (LevelFour (Fin (N + 1)) t)) +
        levelFourMatrixRank t core
      split ≤ full + C * (2 ^ t) ^ (((N + 1) ^ 2 - 1) - 1) ∧
        full ≤ split + C * (2 ^ t) ^ (((N + 1) ^ 2 - 1) - 1) := by
  classical
  obtain ⟨u, w, v, z, core, hu, hw, hclear⟩ := MatrixPivot.exists_clear_completion ha b c d
  obtain ⟨Cu, Tu, hCu⟩ := exists_eventually_scale_ker_le u hu
  obtain ⟨Cw, Tw, hCw⟩ := exists_eventually_scale_ker_le w hw
  obtain ⟨Ca, Ta, hCa⟩ := completedLevelFour_scalar_rank_defect N a ha
  refine ⟨core, Ca + Cu + Cw, max Ta (max Tu Tw), fun t ht => ?_⟩
  let A := MonoidAlgebra Bit (LevelFour (Fin (N + 1)) t)
  let S := Unit ⊕ I
  let ρ := levelFourAlgebraProject (Fin (N + 1)) t
  let project : Matrix S S (LevelFourCompletion N) →+* Matrix S S A := ρ.toRingHom.mapMatrix
  let full := project (Matrix.fromBlocks (MatrixPivot.singleton a) b c d)
  let diag := project (Matrix.fromBlocks (MatrixPivot.singleton a) 0 0 core)
  let L := project (MatrixPivot.lowerShear v)
  let U := project (MatrixPivot.scale u)
  let W := project (MatrixPivot.scale w)
  let H := project (MatrixPivot.upperShear z)
  have hLinverse : project (MatrixPivot.lowerShear (-v)) * L = 1 := by
    simpa only [L, map_mul, map_one, neg_neg] using congrArg project (MatrixPivot.lowerShear_mul_neg (-v))
  have hHinverse : H * project (MatrixPivot.upperShear (-z)) = 1 := by
    simpa only [H, map_mul, map_one] using congrArg project (MatrixPivot.upperShear_mul_neg z)
  have hFact : L * (U * full * W) * H = diag := by
    simpa only [L, U, W, H, full, diag, map_mul, mul_assoc] using congrArg project hclear
  have hRank : matrixRegularRank diag = matrixRegularRank (U * full * W) := calc
    _ = matrixRegularRank (L * (U * full * W) * H) := congrArg (fun M => matrixRegularRank M) hFact.symm
    _ = matrixRegularRank (L * (U * full * W)) := matrixRegularRank_mul_of_rightInverse _ _ _ hHinverse
    _ = _ := matrixRegularRank_mul_of_leftInverse _ _ _ hLinverse
  have hDiag : matrixRegularRank diag =
      Module.finrank Bit (LinearMap.mulLeft Bit (ρ a)).range + levelFourMatrixRank t core := by
    change matrixRegularRank ((Matrix.fromBlocks (MatrixPivot.singleton a) 0 0 core).map ρ) = _
    rw [Matrix.fromBlocks_map]
    simp only [Matrix.map_zero ρ (map_zero ρ)]
    rw [matrixRegularRank_fromBlocks_diagonal]
    exact congrArg (fun k => k + levelFourMatrixRank t core) (matrixRegularRank_singleton (ρ a))
  let loss := (2 ^ t) ^ (((N + 1) ^ 2 - 1) - 1)
  have hTu : Tu ≤ t := (le_max_left Tu Tw).trans ((le_max_right Ta _).trans ht)
  have hTw : Tw ≤ t := (le_max_right Tu Tw).trans ((le_max_right Ta _).trans ht)
  have hTa : Ta ≤ t := (le_max_left Ta _).trans ht
  have huLoss : Module.finrank Bit (matrixRegularAction U).ker ≤ Cu * loss := hCu t hTu
  have hwLoss : Module.finrank Bit (matrixRegularAction W).ker ≤ Cw * loss := hCw t hTw
  have haLoss : Module.finrank Bit A - Module.finrank Bit (LinearMap.mulLeft Bit (ρ a)).range ≤
      Ca * loss := (hCa t hTa).1
  have hpivot : Module.finrank Bit (LinearMap.mulLeft Bit (ρ a)).range ≤ Module.finrank Bit A :=
    LinearMap.finrank_range_le (LinearMap.mulLeft Bit (ρ a))
  have hLow : matrixRegularRank diag ≤ matrixRegularRank full := by
    rw [hRank]
    exact (matrixRegularRank_mul_le (U * full) W).1.trans (matrixRegularRank_mul_le U full).2
  have hHigh : matrixRegularRank full ≤ matrixRegularRank diag + Cu * loss + Cw * loss := by
    have hFirst := (matrixRegularRank_le_mul_add_ker U full).2
    have hSecond := (matrixRegularRank_le_mul_add_ker (U * full) W).1
    rw [← hRank] at hSecond
    omega
  change Module.finrank Bit A + levelFourMatrixRank t core ≤ matrixRegularRank full + (Ca + Cu + Cw) * loss ∧
    matrixRegularRank full ≤ Module.finrank Bit A + levelFourMatrixRank t core + (Ca + Cu + Cw) * loss
  simp only [Nat.add_mul]
  rw [hDiag] at hLow hHigh
  omega

end

end QLDPCEncoding.CongruenceSeed
