import QLDPCEncoding.TannerDefect
import QLDPCEncoding.TannerGauge
import QLDPCEncoding.RecoveryEstimates
import QEC.Coding.ExpanderCodes.LocallyMinimalDistance

/-!
# Small-error soundness on the labelled faces

The patch on a vertex is its error restriction when at least one local
syndrome bit is nonzero. The other patches vanish. The two residual class
words lift to a locally minimal assignment with prescribed face defect.
-/

namespace QLDPCEncoding.Tanner

open QEC.Coding QEC.Coding.LocallyMinimalDistance QEC.Coding.QuantumTanner
open scoped BigOperators

noncomputable section

variable {A B G I : Type} [Group G] [Fintype A] [Fintype B] [Fintype G] [Fintype I]
  [DecidableEq A] [DecidableEq B] [DecidableEq G] [Nonempty A] [Nonempty B]
  (L : PairedLabels A G) (R : PairedLabels B G)

private theorem exists_soundness_patches (side : Bool) (e : Bits (Face A B G))
    (checksAt : I → Vertex G) (syndrome : Bits I)
    {CA : LinearCode Bit A} {CB : LinearCode Bit B} (hΔ : Fintype.card B = Fintype.card A)
    (hlocal : ∀ v, vertexColor v = side → (∀ k, checksAt k = v → syndrome k = 0) →
      restrictCorner L R v e ∈ (dualTensorCode CA CB).carrier) :
    ∃ patch : Bool → Bits (Face A B G),
      (∀ v, vertexColor v = side → restrictCorner L R v (e + patch v.2.1) ∈ (dualTensorCode CA CB).carrier) ∧
      (∀ j, (HammingWeight (e + patch j) : ℝ) ≤ HammingWeight e) ∧
      (HammingWeight (patch false) : ℝ) + HammingWeight (patch true) ≤
        (Fintype.card A : ℝ) ^ 2 * HammingWeight syndrome := by
  classical
  let Δ : ℝ := Fintype.card A
  let marked (v : Vertex G) : Prop := ∃ k, checksAt k = v ∧ syndrome k ≠ 0
  let markedVertices := nonzeroCheckVertices checksAt syndrome
  have hmarked (v : Vertex G) : v ∈ markedVertices ↔ marked v := mem_nonzeroCheckVertices checksAt syndrome v
  let patch (j : Bool) (p : Face A B G) : Bit :=
    if marked (faceVertex L R (side ^^ j) j p) then e p else 0
  let w (j : Bool) := e + patch j
  have hpatch (v : Vertex G) (hv : vertexColor v = side) :
      restrictCorner L R v (patch v.2.1) = if marked v then restrictCorner L R v e else 0 := by
    have hi : (side ^^ v.2.1) = v.1 := by
      rcases v with ⟨i, j, g⟩
      cases i <;> cases j <;> cases side <;> simp_all [vertexColor]
    funext p
    have hf := faceVertex_faceAt L R v p.1 p.2
    by_cases hm : marked v <;> simp [restrictCorner, patch, hi, hf, hm]
  have hrestr (v : Vertex G) (hv : vertexColor v = side) :
      restrictCorner L R v (w v.2.1) ∈ (dualTensorCode CA CB).carrier := by
    have hw : restrictCorner L R v (w v.2.1) = restrictCorner L R v e + restrictCorner L R v (patch v.2.1) := rfl
    rw [hw, hpatch v hv]
    by_cases hm : marked v
    · rw [if_pos hm, binary_add_self]
      exact (dualTensorCode CA CB).carrier.zero_mem
    · rw [if_neg hm, add_zero]
      exact hlocal v hv (fun k hk => not_not.mp (fun hne => hm ⟨k, hk, hne⟩))
  have hwt (j : Bool) : (HammingWeight (w j) : ℝ) ≤ HammingWeight e := by
    rw [LineWords.weight_eq_sum, LineWords.weight_eq_sum]
    apply Finset.sum_le_sum
    intro p _
    by_cases hm : marked (faceVertex L R (side ^^ j) j p)
    · simpa [w, patch, hm, bit_add_self, LineWords.bitIndicator] using
        LineWords.bitIndicator_nonneg (e p)
    · simp [w, patch, hm]
  have hnumber : markedVertices.card ≤ HammingWeight syndrome := card_nonzeroCheckVertices_le checksAt syndrome
  let mass : ℝ := (HammingWeight (patch false) : ℝ) + HammingWeight (patch true)
  have hmass : mass ≤ Δ ^ 2 * HammingWeight syndrome := by
    calc
      _ = ∑ v, if vertexColor v = side then (HammingWeight (restrictCorner L R v (patch v.2.1)) : ℝ) else 0 :=
        (sum_cornerWeight_color_byClass L R side patch).symm
      _ ≤ ∑ v, activeIndicator markedVertices v * Δ ^ 2 := by
        apply Finset.sum_le_sum
        intro v _
        by_cases hv : vertexColor v = side
        · rw [if_pos hv, hpatch v hv]
          by_cases hm : marked v
          · rw [if_pos hm, activeIndicator, if_pos ((hmarked v).mpr hm), one_mul]
            have h := Finset.card_le_univ (hammingSupport (restrictCorner L R v e))
            have hreal : (HammingWeight (restrictCorner L R v e) : ℝ) ≤ (Fintype.card (A × B) : ℝ) := by
              exact_mod_cast h
            simpa only [Δ, Fintype.card_prod, Nat.cast_mul, hΔ, pow_two] using hreal
          · simp [hm, activeIndicator, hmarked v]
        · rw [if_neg hv]
          exact mul_nonneg (activeIndicator_nonneg _ _) (sq_nonneg _)
      _ = Δ ^ 2 * markedVertices.card := by rw [← Finset.sum_mul, sum_activeIndicator, mul_comm]
      _ ≤ _ := mul_le_mul_of_nonneg_left (by exact_mod_cast hnumber) (sq_nonneg Δ)
  exact ⟨patch, hrestr, hwt, hmass⟩

private theorem soundness_of_minimal_word (side : Bool) (e : Bits (Face A B G))
    (checksAt : I → Vertex G) (syndrome : Bits I)
    {CA : LinearCode Bit A} {CB : LinearCode Bit B} {S : Submodule Bit (Bits (Face A B G))} {ρ lam : ℝ}
    (hΔ : Fintype.card B = Fintype.card A) (hρ : 0 < ρ) (hlam : 0 ≤ lam)
    (hL : WalkNormBound (leftSteps L) lam) (hR : WalkNormBound (rightSteps R) lam)
    (he : HasProductExpansion CA CB (ρ * Fintype.card A)) (hγ : 0 < spectralMargin ρ lam)
    (hmin : ∀ c ∈ S, HammingWeight e ≤ HammingWeight (e + c))
    (hlocal : ∀ v, vertexColor v = side → (∀ k, checksAt k = v → syndrome k = 0) →
      restrictCorner L R v e ∈ (dualTensorCode CA CB).carrier)
    (hstab : ∀ v, vertexColor v ≠ side → ∀ z ∈ (tensorCode CA CB).carrier, extendCorner L R v z ∈ S)
    (hradius : (HammingWeight e : ℝ) ≤
      (ρ * spectralMargin ρ lam / (4 * Fintype.card A * quadraticCoefficient ρ (Fintype.card A))) *
        ((Fintype.card A : ℝ) ^ 2 * Fintype.card G)) :
    (HammingWeight e : ℝ) ≤ (Fintype.card A : ℝ) ^ 2 *
      (1 + 2 * (4 * ρ + 8) / spectralMargin ρ lam) * HammingWeight syndrome := by
  let Δ : ℝ := Fintype.card A
  have hΔpos : 0 < Δ := by dsimp [Δ]; exact_mod_cast Fintype.card_pos
  have hg : (0 : ℝ) < Fintype.card G := by exact_mod_cast Fintype.card_pos
  obtain ⟨patch, hrestr, hwt, hmass⟩ := exists_soundness_patches L R side e checksAt syndrome hΔ hlocal
  let w (j : Bool) := e + patch j
  let mass : ℝ := (HammingWeight (patch false) : ℝ) + HammingWeight (patch true)
  have hpos : 0 < ρ * Δ := mul_pos hρ hΔpos
  obtain ⟨h₀, hcodes, hword, hpar, hcost⟩ := LineWords.exists_initial_of_classWords L R side w hpos he hrestr
  have hinit : h₀.RepresentsCoset L R CA CB S side (w false) (w false + w true) := by
    refine ⟨hcodes, fun p => congrFun hpar p, ?_⟩
    rw [hword, binary_add_self]
    exact S.zero_mem
  obtain ⟨h, hcoset, hminLines, hsize⟩ := h₀.exists_locallyMinimal_coset L R hinit hstab
  have hcount : (h.activeEdges.card : ℝ) ≤ 2 * HammingWeight e / (ρ * Δ) := by
    have hsize' : (h.activeEdges.card : ℝ) ≤ h₀.activeEdges.card := by exact_mod_cast hsize
    exact hsize'.trans (hcost.trans (div_le_div_of_nonneg_right (by linarith only [hwt false, hwt true]) hpos.le))
  have hdefectWord : h.faceParity L R = patch false + patch true := by
    rw [funext hcoset.2.1]
    dsimp only [w]
    rw [add_add_add_comm, binary_add_self, zero_add]
  have hdefectWeight : (HammingWeight (h.faceParity L R) : ℝ) ≤ mass := by
    rw [hdefectWord]
    dsimp only [mass]
    exact_mod_cast HammingWeight_add_le (patch false) (patch true)
  have hinc := h.locallyMinimal_defect_incidence L R hcoset.1 hminLines he hΔ hρ hlam hL hR
  have hdefect := hinc.trans (add_le_add le_rfl
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hdefectWeight (by positivity : 0 ≤ 4 * ρ + 8)) hΔpos.le))
  let readout := h.wordOnColor L R side + patch false
  have hs : e + readout ∈ S := by
    simpa only [readout, w, add_assoc, add_left_comm, add_comm] using hcoset.2.2
  have hreadNat := hmin _ hs
  rw [← add_assoc, binary_add_self, zero_add] at hreadNat
  have hread : (HammingWeight e : ℝ) ≤ mass + Δ * h.activeEdges.card := by
    have hw : (HammingWeight e : ℝ) ≤ HammingWeight readout := by exact_mod_cast hreadNat
    have ht : (HammingWeight readout : ℝ) ≤
        (HammingWeight (h.wordOnColor L R side) : ℝ) + HammingWeight (patch false) := by
      exact_mod_cast HammingWeight_add_le (h.wordOnColor L R side) (patch false)
    have hp : (HammingWeight (patch false) : ℝ) ≤ mass := le_add_of_nonneg_right (Nat.cast_nonneg _)
    exact hw.trans (ht.trans ((add_le_add (h.weight_wordOnColor_le L R side hΔ) hp).trans_eq (add_comm _ _)))
  exact small_error_soundness_of_defect hρ hΔpos hg hγ (by positivity) hradius hcount hdefect hmass hread

/-- Soundness for a check map that detects the local orthogonal tensor
spaces and annihilates the like-type stabilizers. -/
theorem small_error_soundness_of_checks (side : Bool) (P : Bits (Face A B G) →ₗ[Bit] Bits I)
    (checksAt : I → Vertex G) (e : Bits (Face A B G))
    {CA : LinearCode Bit A} {CB : LinearCode Bit B} {S : Submodule Bit (Bits (Face A B G))} {ρ lam : ℝ}
    (hΔ : Fintype.card B = Fintype.card A) (hρ : 0 < ρ) (hlam : 0 ≤ lam)
    (hL : WalkNormBound (leftSteps L) lam) (hR : WalkNormBound (rightSteps R) lam)
    (he : HasProductExpansion CA CB (ρ * Fintype.card A)) (hγ : 0 < spectralMargin ρ lam)
    (hzero : S ≤ LinearMap.ker P)
    (hlocal : ∀ u v, vertexColor v = side → (∀ k, checksAt k = v → P u k = 0) →
      restrictCorner L R v u ∈ (dualTensorCode CA CB).carrier)
    (hstab : ∀ v, vertexColor v ≠ side → ∀ z ∈ (tensorCode CA CB).carrier, extendCorner L R v z ∈ S) :
    let w : ℝ := cosetWeight HammingWeight S.toAddSubgroup e
    w ≤ (ρ * spectralMargin ρ lam / (4 * Fintype.card A * quadraticCoefficient ρ (Fintype.card A))) *
        ((Fintype.card A : ℝ) ^ 2 * Fintype.card G) →
      w ≤ (Fintype.card A : ℝ) ^ 2 * (1 + 2 * (4 * ρ + 8) / spectralMargin ρ lam) * HammingWeight (P e) := by
  dsimp only
  intro hradius
  obtain ⟨c, hc, hw⟩ := exists_minimal_coset_representative HammingWeight S.toAddSubgroup e
  have hPe : P (e + c) = P e := by rw [map_add, LinearMap.mem_ker.mp (hzero hc), add_zero]
  have hmin (b : Bits (Face A B G)) (hb : b ∈ S) : HammingWeight (e + c) ≤ HammingWeight (e + c + b) := by
    rw [hw, add_assoc]
    exact Nat.sInf_le ⟨c + b, S.add_mem hc hb, rfl⟩
  rw [← hw] at hradius ⊢
  rw [← hPe]
  exact soundness_of_minimal_word L R side (e + c) checksAt (P (e + c)) hΔ hρ hlam hL hR he hγ
    hmin (hlocal (e + c)) hstab hradius

end

end QLDPCEncoding.Tanner
