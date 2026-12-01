import QLDPCEncoding.Incidence

/-!
# Quantitative recovery estimates

These consequences of the incidence inequality use the counting
estimates on a minimum line assignment. The edge and vertex charges
record their noise and improvement contributions separately.
-/

namespace QLDPCEncoding

noncomputable section

/-- The constants in the improving-vertex inequality after inserting
the incidence charges from the visible mismatch. -/
theorem improving_vertices_of_incidence
    {a Δ lam g N noise improving edgeNoise vertexNoise edgeCount vertexSq : ℝ}
    (ha : 0 < a) (hΔ : 0 < Δ)
    (hE : edgeNoise ≤ 4 * noise) (hV : vertexNoise ≤ 8 * Δ * noise)
    (hEC : edgeCount ≤ 2 * Δ * improving) (hVC : vertexSq ≤ 4 * Δ ^ 2 * improving)
    (hinc : spectralMargin a lam * N ≤ quadraticCoefficient a Δ * N ^ 2 / g +
      (a / Δ) * (edgeNoise + a * Δ * edgeCount) +
        (vertexNoise + a * Δ * vertexSq) / Δ ^ 2) :
    spectralMargin a lam * N ≤ quadraticCoefficient a Δ * N ^ 2 / g +
      (2 * a ^ 2 + 4 * a) * Δ * improving + (4 * a + 8) * noise / Δ := by
  have h₁ := mul_le_mul_of_nonneg_left hE (div_nonneg ha.le hΔ.le)
  have h₂ := div_le_div_of_nonneg_right hV (sq_nonneg Δ)
  have h₃ := mul_le_mul_of_nonneg_left hEC (sq_nonneg a)
  have h₄ := mul_le_mul_of_nonneg_left hVC (div_nonneg ha.le hΔ.le)
  linear_combination (norm := (field_simp [hΔ.ne']; ring_nf; norm_num)) hinc + h₁ + h₂ + h₃ + h₄

/-- Small-error soundness with the stated radius and constant, given
the defect and reconstruction inequalities for the minimum assignment. -/
theorem small_error_soundness_of_defect
    {ρ Δ lam g w t N patch : ℝ} (hρ : 0 < ρ) (hΔ : 0 < Δ) (hg : 0 < g)
    (hγ : 0 < spectralMargin ρ lam) (hN : 0 ≤ N)
    (hradius : w ≤
      (ρ * spectralMargin ρ lam / (4 * Δ * quadraticCoefficient ρ Δ)) * (Δ ^ 2 * g))
    (hcount : N ≤ 2 * w / (ρ * Δ))
    (hdefect : spectralMargin ρ lam * N ≤ quadraticCoefficient ρ Δ * N ^ 2 / g +
      (4 * ρ + 8) * patch / Δ)
    (hpatch : patch ≤ Δ ^ 2 * t) (hread : w ≤ patch + Δ * N) :
    w ≤ Δ ^ 2 * (1 + 2 * (4 * ρ + 8) / spectralMargin ρ lam) * t := by
  have hA : 0 < quadraticCoefficient ρ Δ := by
    unfold quadraticCoefficient
    positivity
  have hbudget : N ≤ spectralMargin ρ lam * g / (2 * quadraticCoefficient ρ Δ) := by
    apply hcount.trans
    apply (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hradius (by norm_num : (0 : ℝ) ≤ 2))
      (mul_nonneg hρ.le hΔ.le)).trans_eq
    field_simp [hρ.ne', hΔ.ne', hA.ne']
    <;> ring
  exact sequential_residual_bound hΔ hγ hg hA (by positivity) hN hbudget hdefect
    hpatch (hread.trans (add_le_add_left hpatch _))

/-- A common upper bound on data and syndrome error supplies the two
sector budgets at the manuscript's block-length normalization. -/
theorem common_component_budget {L Δ A γ g w t : ℝ}
    (hΔ : 0 < Δ) (hw : 0 ≤ w) (ht : 0 ≤ t) (hA : 0 < A)
    (h : w + t ≤ (γ / (2 * A * Δ ^ 2 * max L (2 * Δ ^ 3))) * (Δ ^ 2 * g)) :
    L * w + 2 * Δ ^ 3 * t ≤ γ * g / (2 * A) := by
  let D := max L (2 * Δ ^ 3)
  have hD : 0 < D := (by positivity : 0 < 2 * Δ ^ 3).trans_le (le_max_right _ _)
  calc
    _ ≤ D * w + D * t :=
      add_le_add (mul_le_mul_of_nonneg_right (le_max_left _ _) hw)
        (mul_le_mul_of_nonneg_right (le_max_right _ _) ht)
    _ = D * (w + t) := (mul_add ..).symm
    _ ≤ D * ((γ / (2 * A * Δ ^ 2 * D)) * (Δ ^ 2 * g)) :=
      mul_le_mul_of_nonneg_left h hD.le
    _ = _ := by field_simp [hD.ne', hA.ne', hΔ.ne']

def parallelStepFactor (a Δ lam H : ℝ) : ℝ := spectralMargin a lam / (2 * (2 * a ^ 2 + 4 * a) * Δ ^ 2 * H)

def parallelNoiseFactor (a lam : ℝ) : ℝ := 1 + 2 * (4 * a + 8) / spectralMargin a lam

theorem parallelStepFactor_bounds {a Δ lam H : ℝ} (ha : 0 < a) (hΔ : 1 ≤ Δ) (hH : 1 ≤ H)
    (hlam : 0 ≤ lam) (hγ : 0 < spectralMargin a lam) :
    0 < parallelStepFactor a Δ lam H ∧ parallelStepFactor a Δ lam H < 1 := by
  have hd : 0 < Δ := lt_of_lt_of_le zero_lt_one hΔ
  have hHpos : 0 < H := lt_of_lt_of_le zero_lt_one hH
  have hden : 0 < 2 * (2 * a ^ 2 + 4 * a) * Δ ^ 2 * H := by positivity
  unfold parallelStepFactor
  refine ⟨div_pos hγ hden, (div_lt_iff₀ hden).mpr ?_⟩
  rw [one_mul]
  have hmargin : spectralMargin a lam ≤ a ^ 2 := sub_le_self _ (mul_nonneg (by positivity) hlam)
  have hcoeff : a ^ 2 < 2 * (2 * a ^ 2 + 4 * a) := by nlinarith only [ha, sq_nonneg a]
  have hdSq : 1 ≤ Δ ^ 2 := one_le_pow₀ hΔ
  have hle : 2 * (2 * a ^ 2 + 4 * a) ≤ 2 * (2 * a ^ 2 + 4 * a) * Δ ^ 2 * H := by
    calc
      _ = 2 * (2 * a ^ 2 + 4 * a) * 1 := (mul_one _).symm
      _ ≤ 2 * (2 * a ^ 2 + 4 * a) * Δ ^ 2 := mul_le_mul_of_nonneg_left hdSq (by positivity)
      _ ≤ _ := by simpa only [mul_one] using mul_le_mul_of_nonneg_left hH (by positivity :
        0 ≤ 2 * (2 * a ^ 2 + 4 * a) * Δ ^ 2)
  exact hmargin.trans_lt (hcoeff.trans_le hle)

/-- One parallel round contracts the visible mismatch up to the fixed
noise contribution when its batch captures the stated fraction of moves. -/
theorem parallel_mismatch_step {a Δ lam g N noise improving H z z' : ℝ}
    (ha : 0 < a) (hΔ : 0 < Δ) (hg : 0 < g) (hH : 0 < H) (hγ : 0 < spectralMargin a lam) (hN : 0 ≤ N)
    (hbudget : N ≤ spectralMargin a lam * g / (2 * quadraticCoefficient a Δ))
    (hcount : spectralMargin a lam * N ≤ quadraticCoefficient a Δ * N ^ 2 / g +
      (2 * a ^ 2 + 4 * a) * Δ * improving + (4 * a + 8) * noise / Δ)
    (hvis : z ≤ Δ * N + noise) (hbatch : improving ≤ H * (z - z')) :
    z' ≤ (1 - parallelStepFactor a Δ lam H) * z +
      parallelStepFactor a Δ lam H * parallelNoiseFactor a lam * noise := by
  let γ := spectralMargin a lam
  let A := quadraticCoefficient a Δ
  let B := 2 * a ^ 2 + 4 * a
  let C := 4 * a + 8
  change γ * N ≤ A * N ^ 2 / g + B * Δ * improving + C * noise / Δ at hcount
  change N ≤ γ * g / (2 * A) at hbudget
  have hA : 0 < A := by dsimp [A, quadraticCoefficient]; positivity
  have hB : 0 < B := by dsimp [B]; positivity
  have hγpos : 0 < γ := hγ
  have hquad : A * N ^ 2 / g ≤ γ * N / 2 := by
    have h := mul_le_mul_of_nonneg_right ((le_div_iff₀ (mul_pos (by norm_num) hA)).mp hbudget) hN
    apply (div_le_div_iff₀ hg (by norm_num : (0 : ℝ) < 2)).mpr
    nlinarith only [h]
  have hcost : γ * N / 2 ≤ B * Δ * improving + C * noise / Δ := by linarith only [hcount, hquad]
  have hdrop : B * Δ * improving ≤ B * Δ * (H * (z - z')) :=
    mul_le_mul_of_nonneg_left hbatch (mul_nonneg hB.le hΔ.le)
  have hm : z ≤ (2 * B * Δ ^ 2 * H / γ) * (z - z') + parallelNoiseFactor a lam * noise := by
    calc
      _ ≤ Δ * N + noise := hvis
      _ = (2 * Δ / γ) * (γ * N / 2) + noise := by field_simp [hγpos.ne']
      _ ≤ (2 * Δ / γ) * (B * Δ * (H * (z - z')) + C * noise / Δ) + noise :=
        add_le_add (mul_le_mul_of_nonneg_left (hcost.trans (add_le_add hdrop le_rfl)) (by positivity)) le_rfl
      _ = _ := by
        change _ = (2 * B * Δ ^ 2 * H / γ) * (z - z') + (1 + 2 * C / γ) * noise
        field_simp [hγpos.ne', hΔ.ne'] <;> ring
  let b := parallelStepFactor a Δ lam H
  have hb : 0 < b := by
    change 0 < γ / (2 * B * Δ ^ 2 * H)
    exact div_pos hγpos (by positivity)
  have hrecip : b * (2 * B * Δ ^ 2 * H / γ) = 1 := by
    change γ / (2 * B * Δ ^ 2 * H) * (2 * B * Δ ^ 2 * H / γ) = 1
    field_simp [hγpos.ne', hB.ne', hΔ.ne', hH.ne']
  have h := mul_le_mul_of_nonneg_left hm hb.le
  rw [mul_add, ← mul_assoc b (2 * B * Δ ^ 2 * H / γ), hrecip, one_mul,
    ← mul_assoc b (parallelNoiseFactor a lam)] at h
  change z' ≤ (1 - b) * z + b * parallelNoiseFactor a lam * noise
  linarith only [h]

theorem parallel_mismatch_iterated {z : ℕ → ℝ} {b c noise : ℝ} (hb : b ≤ 1)
    (hstep : ∀ j, z (j + 1) ≤ (1 - b) * z j + b * c * noise) (j : ℕ) :
    z j ≤ (1 - b) ^ j * z 0 + (1 - (1 - b) ^ j) * c * noise := by
  induction j with
  | zero => simp
  | succ j ih =>
    refine (hstep j).trans ((add_le_add (mul_le_mul_of_nonneg_left ih (sub_nonneg.mpr hb)) le_rfl).trans_eq ?_)
    rw [pow_succ]
    ring

end

end QLDPCEncoding
