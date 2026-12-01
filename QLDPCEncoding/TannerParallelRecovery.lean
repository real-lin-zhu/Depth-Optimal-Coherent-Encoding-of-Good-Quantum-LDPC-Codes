import QLDPCEncoding.TannerParallelMoves
import QLDPCEncoding.TannerSequentialRecovery

/-!
# Accumulated corrections in parallel recovery

Each parallel step updates the visible mismatch and readout together.
The total number of applied moves is charged to the original mismatch,
which keeps every hidden assignment inside the component budget.
-/

namespace QLDPCEncoding.Tanner

open QEC.Coding QEC.Coding.LocallyMinimalDistance QEC.Coding.QuantumTanner

noncomputable section

variable {A B G : Type} [Group G] [Fintype A] [Fintype B] [Fintype G]
  [DecidableEq A] [DecidableEq B] [DecidableEq G]
  (L : PairedLabels A G) (R : PairedLabels B G) {CA : LinearCode Bit A} {CB : LinearCode Bit B}

/-- The visible mismatch and accumulated correction after a fixed number of rounds. -/
def parallelRunFromPatches (allowed : List (VertexMove (G := G) CA CB)) (side : Bool)
    (p₀ p₁ : Bits (Face A B G)) : ℕ → Bits (Face A B G) × Bits (Face A B G)
  | 0 => (p₀ + p₁, p₀)
  | j + 1 =>
    let s := parallelRunFromPatches allowed side p₀ p₁ j
    (parallelVisibleStep L R allowed s.1, s.2 + parallelReadoutStep L R allowed side s.1)

private theorem parallelRun_lines (allowed : List (VertexMove (G := G) CA CB)) (hwhole : ∀ m, m ∈ allowed)
    (side : Bool) (p₀ p₁ e b noise : Bits (Face A B G)) (h₀ : LineWords A B G)
    (hΔ : Fintype.card B = Fintype.card A) (hc : h₀.RespectsCodes CA CB)
    (hz : h₀.faceParity L R + noise = p₀ + p₁) (hr : h₀.wordOnColor L R side = e + p₀ + b) (j : ℕ) :
    let s := parallelRunFromPatches L R allowed side p₀ p₁ j
    ∃ h : LineWords A B G, h.RespectsCodes CA CB ∧ h.faceParity L R + noise = s.1 ∧
      h.wordOnColor L R side = e + s.2 + b ∧
      h.activeEdges.card + (Fintype.card A + Fintype.card B) * HammingWeight s.1 ≤
        h₀.activeEdges.card + (Fintype.card A + Fintype.card B) * HammingWeight (p₀ + p₁) := by
  induction j with
  | zero => exact ⟨h₀, hc, hz, hr, le_rfl⟩
  | succ j ih =>
    let s := parallelRunFromPatches L R allowed side p₀ p₁ j
    obtain ⟨h, hcode, hp, hread, hcount⟩ := ih
    obtain ⟨h', hcode', hp', hread', hcount'⟩ := exists_parallelLineUpdate L R allowed side h s.1 noise hcode hp
    refine ⟨h', hcode', hp', ?_, ?_⟩
    · change h'.wordOnColor L R side = e + (s.2 + parallelReadoutStep L R allowed side s.1) + b
      rw [hread', hread]
      abel
    · let d := Fintype.card A + Fintype.card B
      let k := (selectParallelGrids L R (improvingVertices L R CA CB s.1)).card
      let w := HammingWeight (parallelVisibleStep L R allowed s.1)
      have hdrop : w + k ≤ HammingWeight s.1 := parallelVisibleStep_batch_drop L R allowed hwhole s.1 hΔ
      change h'.activeEdges.card + d * w ≤ h₀.activeEdges.card + d * HammingWeight (p₀ + p₁)
      calc
        _ ≤ (h.activeEdges.card + d * k) + d * w := Nat.add_le_add hcount' le_rfl
        _ = h.activeEdges.card + d * (w + k) := by ring
        _ ≤ h.activeEdges.card + d * HammingWeight s.1 := Nat.add_le_add le_rfl (Nat.mul_le_mul_left d hdrop)
        _ ≤ _ := hcount

private theorem parallelRun_minimumLines (allowed : List (VertexMove (G := G) CA CB)) (hwhole : ∀ m, m ∈ allowed)
    (side : Bool) (p₀ p₁ e b noise : Bits (Face A B G)) (h₀ : LineWords A B G) {S : Submodule Bit (Bits (Face A B G))}
    (hΔ : Fintype.card B = Fintype.card A) (hc : h₀.RespectsCodes CA CB)
    (hz : h₀.faceParity L R + noise = p₀ + p₁) (hr : h₀.wordOnColor L R side = e + p₀ + b)
    (hst : ∀ v, vertexColor v ≠ side → ∀ w ∈ (tensorCode CA CB).carrier, extendCorner L R v w ∈ S) (j : ℕ) :
    let s := parallelRunFromPatches L R allowed side p₀ p₁ j
    ∃ h : LineWords A B G, h.RespectsCodes CA CB ∧ h.LocallyLineMinimal L R CA CB ∧ h.faceParity L R + noise = s.1 ∧
      h.wordOnColor L R side + (e + s.2 + b) ∈ S ∧
      h.activeEdges.card + (Fintype.card A + Fintype.card B) * HammingWeight s.1 ≤
        h₀.activeEdges.card + (Fintype.card A + Fintype.card B) * HammingWeight (p₀ + p₁) := by
  obtain ⟨h, hcode, hp, hread, hcount⟩ := parallelRun_lines L R allowed hwhole side p₀ p₁ e b noise h₀ hΔ hc hz hr j
  have hinit : h.RepresentsCoset L R CA CB S side (h.wordOnColor L R side) (h.faceParity L R) := by
    refine ⟨hcode, fun _ => rfl, ?_⟩
    rw [binary_add_self]
    exact S.zero_mem
  obtain ⟨h', hh, hminimal, hsize⟩ := LineWords.exists_locallyMinimal_coset L R h hinit hst
  refine ⟨h', hh.1, hminimal, ?_, ?_, (Nat.add_le_add hsize le_rfl).trans hcount⟩
  · rwa [funext hh.2.1]
  · rw [← hread]
    exact hh.2.2

private theorem full_parameter_budget {ρ lam Δ g N : ℝ} (hρ : 0 < ρ) (hΔ : 0 < Δ) (hg : 0 < g)
    (hlam : 0 ≤ lam) (hγ : 0 < spectralMargin (ρ / 2) lam) (hN : 0 ≤ N)
    (hcap : N ≤ spectralMargin (ρ / 2) lam * g / (2 * quadraticCoefficient (ρ / 2) Δ)) :
    0 < spectralMargin ρ lam ∧ N ≤ spectralMargin ρ lam * g / (2 * quadraticCoefficient ρ Δ) := by
  have hmargin : 2 * spectralMargin (ρ / 2) lam ≤ spectralMargin ρ lam := by
    unfold spectralMargin
    nlinarith only [sq_nonneg ρ, hlam]
  have hcoeff : quadraticCoefficient ρ Δ ≤ 2 * quadraticCoefficient (ρ / 2) Δ := by
    unfold quadraticCoefficient
    linarith only [(by positivity : 0 ≤ 2 / Δ)]
  have hhalf : 0 < quadraticCoefficient (ρ / 2) Δ := by unfold quadraticCoefficient; positivity
  have hwhole : 0 < quadraticCoefficient ρ Δ := by unfold quadraticCoefficient; positivity
  refine ⟨(by positivity : 0 < 2 * spectralMargin (ρ / 2) lam).trans_le hmargin,
    (le_div_iff₀ (by positivity)).mpr ?_⟩
  have h₁ := mul_le_mul_of_nonneg_left hcoeff (mul_nonneg hN (by norm_num : 0 ≤ (2 : ℝ)))
  have h₂ := mul_le_mul_of_nonneg_left ((le_div_iff₀ (by positivity)).mp hcap) (by norm_num : 0 ≤ (2 : ℝ))
  have h₃ := mul_le_mul_of_nonneg_right hmargin hg.le
  nlinarith only [h₁, h₂, h₃]

variable [Nonempty A] [Nonempty B]

/-- The parallel residual guarantee after a round count whose geometric
error term is below one half. -/
theorem parallelCorrection_residual (allowed : List (VertexMove (G := G) CA CB)) (hwhole : ∀ m, m ∈ allowed)
    (side : Bool) (e p₀ p₁ b noise : Bits (Face A B G)) (h₀ : LineWords A B G)
    {S : Submodule Bit (Bits (Face A B G))} {ρ lam : ℝ} {t : ℕ}
    (hΔ : Fintype.card B = Fintype.card A) (hρ : 0 < ρ) (hlam : 0 ≤ lam)
    (hL : WalkNormBound (leftSteps L) lam) (hR : WalkNormBound (rightSteps R) lam)
    (he : HasProductExpansion CA CB (ρ * Fintype.card A)) (hγ : 0 < spectralMargin (ρ / 2) lam)
    (hstab : ∀ v, vertexColor v ≠ side → ∀ w ∈ (tensorCode CA CB).carrier, extendCorner L R v w ∈ S)
    (hcodes : h₀.RespectsCodes CA CB) (hinit_read : h₀.wordOnColor L R side = e + p₀ + b)
    (hinit_parity : h₀.faceParity L R + noise = p₀ + p₁)
    (hbudget : (h₀.activeEdges.card : ℝ) + 2 * (Fintype.card A : ℝ) * HammingWeight (p₀ + p₁) ≤
      spectralMargin (ρ / 2) lam * Fintype.card G / (2 * quadraticCoefficient (ρ / 2) (Fintype.card A)))
    (hnoise : (HammingWeight noise : ℝ) ≤ (Fintype.card A : ℝ) ^ 2 * t)
    (hb : (HammingWeight b : ℝ) ≤ (Fintype.card A : ℝ) ^ 2 * t)
    (j : ℕ) (hrounds : (1 - parallelStepFactor (ρ / 2) (Fintype.card A) lam (1 + 3 * (Fintype.card A : ℝ) ^ 2)) ^ j *
      Fintype.card (Face A B G) < 1 / 2) :
    (cosetWeight HammingWeight S.toAddSubgroup (e + (parallelRunFromPatches L R allowed side p₀ p₁ j).2) : ℝ) ≤
      (Fintype.card A : ℝ) ^ 2 *
        (1 + 2 * ((4 * ρ + 8) * (parallelNoiseFactor (ρ / 2) lam + 2)) / spectralMargin ρ lam) * t := by
  let Δ : ℝ := Fintype.card A
  let a := ρ / 2
  let H := 1 + 3 * Δ ^ 2
  let rate := parallelStepFactor a Δ lam H
  let c := parallelNoiseFactor a lam
  let state := parallelRunFromPatches L R allowed side p₀ p₁
  let weight (k : ℕ) : ℝ := HammingWeight (state k).1
  have hΔpos : 0 < Δ := by dsimp only [Δ]; exact_mod_cast Fintype.card_pos
  have hΔone : 1 ≤ Δ := by dsimp only [Δ]; exact_mod_cast (Nat.succ_le_of_lt Fintype.card_pos : 1 ≤ Fintype.card A)
  have ha : 0 < a := by dsimp [a]; positivity
  have hg : (0 : ℝ) < Fintype.card G := by exact_mod_cast Fintype.card_pos
  have hHone : 1 ≤ H := le_add_of_nonneg_right (by positivity : 0 ≤ 3 * Δ ^ 2)
  have hrate : 0 < rate ∧ rate < 1 := parallelStepFactor_bounds ha hΔone hHone hlam hγ
  have hcpos : 0 ≤ c := by dsimp only [c, parallelNoiseFactor]; positivity
  have hpow : 0 ≤ (1 - rate) ^ j := pow_nonneg (sub_nonneg.mpr hrate.2.le) _
  have hmin (k : ℕ) := parallelRun_minimumLines L R allowed hwhole side p₀ p₁ e b noise h₀ hΔ hcodes
    hinit_parity hinit_read hstab k
  have hcap (h : LineWords A B G) (k : ℕ)
      (ht : h.activeEdges.card + (Fintype.card A + Fintype.card B) * HammingWeight (state k).1 ≤
        h₀.activeEdges.card + (Fintype.card A + Fintype.card B) * HammingWeight (p₀ + p₁)) :
      (h.activeEdges.card : ℝ) ≤ spectralMargin a lam * Fintype.card G / (2 * quadraticCoefficient a Δ) := by
    have hreal : (h.activeEdges.card : ℝ) + ((Fintype.card A : ℝ) + Fintype.card B) * weight k ≤
        h₀.activeEdges.card + ((Fintype.card A : ℝ) + Fintype.card B) * HammingWeight (p₀ + p₁) := by
      dsimp only [weight]
      exact_mod_cast ht
    rw [hΔ, ← two_mul] at hreal
    exact (le_add_of_nonneg_right (by positivity : 0 ≤ 2 * Δ * weight k)).trans (hreal.trans hbudget)
  have hstep (k : ℕ) : weight (k + 1) ≤ (1 - rate) * weight k + rate * c * HammingWeight noise := by
    obtain ⟨h, hc, hm, hp, _, ht⟩ := hmin k
    have h := parallelVisibleStep_contraction L R allowed hwhole h noise hc hm he hγ hΔ hρ hlam hL hR (hcap _ _ ht)
    dsimp only at h
    rw [hp] at h
    exact h
  have hiter := parallel_mismatch_iterated hrate.2.le hstep j
  have hzero : weight 0 ≤ Fintype.card (Face A B G) := by
    change (HammingWeight (p₀ + p₁) : ℝ) ≤ _
    exact_mod_cast Finset.card_le_univ (hammingSupport (p₀ + p₁))
  have hsmall : (1 - rate) ^ j * weight 0 < 1 / 2 := (mul_le_mul_of_nonneg_left hzero hpow).trans_lt hrounds
  have hnoisePart : (1 - (1 - rate) ^ j) * c * HammingWeight noise ≤ c * HammingWeight noise := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (sub_le_self 1 hpow) hcpos) (by positivity : (0 : ℝ) ≤ HammingWeight noise)
  have hweight : weight j < 1 / 2 + c * HammingWeight noise := hiter.trans_lt (add_lt_add_of_lt_of_le hsmall hnoisePart)
  obtain ⟨h, hcodes', hlocal, hpar, hread, ht⟩ := hmin j
  obtain ⟨hγfull, hcapfull⟩ := full_parameter_budget hρ hΔpos hg hlam hγ (by positivity) (hcap h j ht)
  have hparity : h.faceParity L R = (state j).1 + noise := by
    rw [← hpar, add_assoc, binary_add_self, add_zero]
  have htri : (HammingWeight (h.faceParity L R) : ℝ) ≤ weight j + HammingWeight noise := by
    rw [hparity]
    dsimp only [weight]
    exact_mod_cast HammingWeight_add_le (state j).1 noise
  have hdefect : (HammingWeight (h.faceParity L R) : ℝ) ≤ (c + 2) * HammingWeight noise := by
    by_cases hn : HammingWeight noise = 0
    · have hv : (HammingWeight (state j).1 : ℝ) < 1 / 2 := by simpa only [weight, hn, Nat.cast_zero, mul_zero, add_zero] using hweight
      have hv' : HammingWeight (state j).1 < 1 := by exact_mod_cast hv.trans (by norm_num : (1 / 2 : ℝ) < 1)
      have hw : HammingWeight (state j).1 = 0 := by omega
      simpa only [weight, hn, hw, Nat.cast_zero, mul_zero, add_zero] using htri
    · have hn' : (1 : ℝ) ≤ HammingWeight noise := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn
      linarith only [htri, hweight.le, hn']
  have hdefect' : (HammingWeight (h.faceParity L R) : ℝ) ≤ (c + 2) * (Δ ^ 2 * t) :=
    hdefect.trans (mul_le_mul_of_nonneg_left hnoise (by positivity))
  have hinc := h.locallyMinimal_defect_incidence L R hcodes' hlocal he hΔ hρ hlam hL hR
  have hstop : spectralMargin ρ lam * h.activeEdges.card ≤ quadraticCoefficient ρ Δ * (h.activeEdges.card : ℝ) ^ 2 /
      Fintype.card G + ((4 * ρ + 8) * (c + 2)) * (Δ ^ 2 * t) / Δ := by
    apply hinc.trans (add_le_add le_rfl ?_)
    simpa only [mul_assoc] using div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hdefect' (by positivity : 0 ≤ 4 * ρ + 8)) hΔpos.le
  have hs : (e + (state j).2) + (h.wordOnColor L R side + b) ∈ S := by
    simpa only [add_assoc, add_comm, add_left_comm] using hread
  have hreadBound := (cosetWeight_le_of_readout L R h side (e + (state j).2) b hΔ hs).trans (add_le_add hb le_rfl)
  exact sequential_residual_bound hΔpos hγfull hg (by unfold quadraticCoefficient; positivity)
    (by positivity) (by positivity) hcapfull hstop le_rfl hreadBound

end

end QLDPCEncoding.Tanner
