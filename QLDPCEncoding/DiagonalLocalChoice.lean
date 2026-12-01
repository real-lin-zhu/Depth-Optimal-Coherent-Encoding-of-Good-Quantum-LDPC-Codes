import QLDPCEncoding.BinaryBallEntropy
import QLDPCEncoding.PairedLocalChoice

/-!
# One local matrix with full paired rank and positive kernel distance
-/

namespace QLDPCEncoding

open QEC.Coding QEC.Coding.ProductExpansion

noncomputable section

variable {A B C : Type} [Fintype A] [Fintype B] [Fintype C]

def HasRelativeKernelDistance (F : Matrix C A Bit) (η : ℝ) : Prop :=
  ∀ x : Bits A, F.mulVecLin x = 0 → x ≠ 0 → η * Fintype.card A ≤ (HammingWeight x : ℝ)

/-- The failure fraction for the uniform local matrix is bounded by
the binary entropy estimate divided by one bit of probability per row. -/
theorem finiteUniformMass_kernelDistance_failure {η : ℝ} (hη : 0 < η) (hHalf : η ≤ 1 / 2) :
    finiteUniformMass (Matrix C A Bit) (fun F => ¬ HasRelativeKernelDistance F η) ≤
      Real.exp (Real.binEntropy η * Fintype.card A) / (2 : ℝ) ^ Fintype.card C := by
  classical
  let d := ⌈η * Fintype.card A⌉₊
  let bad (F : Matrix C A Bit) := ∃ x : Bits A, x ≠ 0 ∧ HammingWeight x < d ∧ F.mulVec x = 0
  have hCover (F : Matrix C A Bit) (hF : ¬ HasRelativeKernelDistance F η) : bad F := by
    by_contra hn
    apply hF
    intro x hx hne
    exact le_of_not_gt (fun hl => hn ⟨x, hne, Nat.lt_ceil.mpr hl, hx⟩)
  have hCount : Nat.card {F : Matrix C A Bit // bad F} * 2 ^ Fintype.card C ≤
      Nat.card {x : Bits A // HammingWeight x < d} * Nat.card (Matrix C A Bit) := by
    simpa only [bad, badChecksForDistance, Nat.card_eq_fintype_card (α := Bit), ZMod.card] using
      card_badChecksForDistance_mul_field_pow_rows_le (F := Bit) (W := A) (R := C) d
  have hMass : finiteUniformMass (Matrix C A Bit) bad ≤
      (Nat.card {x : Bits A // HammingWeight x < d} : ℝ) / (2 : ℝ) ^ Fintype.card C := by
    simpa only [Nat.cast_pow, Nat.cast_ofNat] using
      finiteUniformMass_le_div_of_card_mul_le (p := bad) (by positivity) hCount
  exact (finiteUniformMass_mono hCover).trans (hMass.trans
    (div_le_div_of_nonneg_right (card_binaryLowWeightWords_le_binEntropy (I := A) hη hHalf) (by positivity)))

private theorem exists_not_of_uniformMass_lt_one {Ω : Type*} [Finite Ω] [Nonempty Ω]
    (p : Ω → Prop) (hp : finiteUniformMass Ω p < 1) : ∃ x, ¬ p x := by
  by_contra! h
  have hs : Function.Surjective (Subtype.val : {x : Ω // p x} → Ω) := fun x => ⟨⟨x, h x⟩, rfl⟩
  have hCard : (Nat.card Ω : ℝ) ≤ Nat.card {x : Ω // p x} := by
    exact_mod_cast Nat.card_le_card_of_surjective _ hs
  have hPos : 0 < (Nat.card Ω : ℝ) := by exact_mod_cast Nat.card_pos
  unfold finiteUniformMass at hp
  have := (div_lt_iff₀ hPos).mp hp
  linarith only [this, hCard]

omit [Fintype A] [Fintype C] in
/-- At one quarter as many rows as labels, a single binary matrix
satisfies both the paired-rank and classical-distance tests. -/
theorem exists_diagonalLocalMatrix {G : Type} [Group G] (L : PairedLabels (Bool × B) G)
    (hσ : ∀ p, L.inverse p = (!p.1, p.2)) (hB : 16 ≤ Fintype.card B) {η : ℝ}
    (hη : 0 < η) (hHalf : η ≤ 1 / 2) (hEntropy : Real.binEntropy η < Real.log 2 / 8) :
    let r := Fintype.card (Bool × B) / 4
    ∃ F : Matrix (Fin r) (Bool × B) Bit,
      Function.Surjective (pairedMatrixSum F).mulVec ∧ HasRelativeKernelDistance F η := by
  let n := Fintype.card (Bool × B)
  let r := n / 4
  have hn : n = 2 * Fintype.card B := by simp only [n, Fintype.card_prod, Fintype.card_bool]
  have hSize : r + 2 ≤ Fintype.card B := by dsimp only [r]; omega
  have hr : 2 ≤ r := by dsimp only [r]; omega
  have hMargin : n + 16 ≤ 8 * r := by dsimp only [r]; omega
  have hLog : 0 < Real.log 2 := by positivity
  have hExp : Real.exp (Real.binEntropy η * n) ≤ (2 : ℝ) ^ (r - 2) := calc
    _ ≤ Real.exp (Real.log 2 * ((r - 2 : ℕ) : ℝ)) := by
      apply Real.exp_le_exp.mpr
      have hnScale : (n : ℝ) + 16 ≤ 8 * (r : ℝ) := by exact_mod_cast hMargin
      have hm : (n : ℝ) / 8 ≤ ((r - 2 : ℕ) : ℝ) := by rw [Nat.cast_sub hr]; linarith
      have hOne := mul_le_mul_of_nonneg_right hEntropy.le (Nat.cast_nonneg n)
      have hTwo := mul_le_mul_of_nonneg_left hm hLog.le
      linarith only [hOne, hTwo]
    _ = _ := by rw [mul_comm, Real.exp_nat_mul, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
  let Ω := Matrix (Fin r) (Bool × B) Bit
  let badRank (F : Ω) := ¬ Function.Surjective (augmentedEndpointStack L F).mulVec
  let badDistance (F : Ω) := ¬ HasRelativeKernelDistance F η
  have hRank : finiteUniformMass Ω badRank ≤ (1 : ℝ) / 4 := by
    have h := paired_rank_fraction_le_of_gap (C := Fin r) (B := B) 2 (by simpa only [Fintype.card_fin] using hSize)
    exact (pairedEndpointStack_failure_bound (C := Fin r) L hσ).trans (by norm_num at h ⊢; exact h)
  have hDistance : finiteUniformMass Ω badDistance ≤ (1 : ℝ) / 4 := by
    have hPow : (2 : ℝ) ^ r = (2 : ℝ) ^ (r - 2) * 4 := calc
      _ = (2 : ℝ) ^ (r - 2 + 2) := congrArg (fun k : ℕ => (2 : ℝ) ^ k) (Nat.sub_add_cancel hr).symm
      _ = _ := by rw [pow_add]; norm_num
    calc
      _ ≤ Real.exp (Real.binEntropy η * n) / (2 : ℝ) ^ r := by
        simpa only [Fintype.card_fin] using
          finiteUniformMass_kernelDistance_failure (A := Bool × B) (C := Fin r) hη hHalf
      _ ≤ (2 : ℝ) ^ (r - 2) / (2 : ℝ) ^ r := div_le_div_of_nonneg_right hExp (by positivity)
      _ = 1 / 4 := by
        rw [hPow, ← div_div, div_self (by positivity : (2 : ℝ) ^ (r - 2) ≠ 0)]
  have hBad : finiteUniformMass Ω (fun F => badRank F ∨ badDistance F) < 1 :=
    (finiteUniformMass_or_le badRank badDistance).trans_lt (by linarith only [hRank, hDistance])
  obtain ⟨F, hF⟩ := exists_not_of_uniformMass_lt_one _ hBad
  exact ⟨F, (augmentedEndpointStack_surjective_iff_pairedSum L hσ F).mp (not_not.mp (fun h => hF (Or.inl h))),
    not_not.mp (fun h => hF (Or.inr h))⟩

end

end QLDPCEncoding
