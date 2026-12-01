import QLDPCEncoding.TannerGauge

/-!
# Minimum patches for a reported syndrome

Each patch depends on the bits reported at its vertex. The two classes
assemble these local words into two words on the physical faces.
-/

namespace QLDPCEncoding.Tanner

open QEC.Coding QEC.Coding.QuantumTanner
open scoped BigOperators

noncomputable section

variable {A B G : Type} [Group G] [DecidableEq G] (L : PairedLabels A G) (R : PairedLabels B G)

theorem restrictCorner_extendCorner (v : Vertex G) (w : Bits (A × B)) :
    restrictCorner L R v (extendCorner L R v w) = w := by
  funext ⟨a, b⟩
  change extendCorner L R v w (L.corner R v.1 v.2.1 (a, b, v.2.2)) = w (a, b)
  rw [extendCorner_apply, L.corner_involutive R v.1 v.2.1]
  simp

def assemblePatches (side j : Bool) (patch : Vertex G → Bits (A × B)) : Bits (Face A B G) := fun p =>
  let i := side ^^ j
  let q := L.corner R i j p
  patch (faceVertex L R i j p) (q.1, q.2.1)

theorem restrictCorner_assemblePatches (side : Bool) (patch : Vertex G → Bits (A × B))
    (v : Vertex G) (hv : vertexColor v = side) :
    restrictCorner L R v (assemblePatches L R side v.2.1 patch) = patch v := by
  have hflags : (side ^^ v.2.1) = v.1 := by
    rcases v with ⟨i, j, g⟩
    cases i <;> cases j <;> cases side <;> simp_all [vertexColor]
  funext ⟨a, b⟩
  simp only [restrictCorner, assemblePatches, hflags, faceVertex_faceAt]
  rw [faceAt, L.corner_involutive R v.1 v.2.1]

variable {I : Type} [Fintype A] [Fintype B]
  (P : Bits (Face A B G) →ₗ[Bit] Bits I) (checksAt : I → Vertex G) (reported : Bits I)

private def feasiblePatches (v : Vertex G) : Finset (Bits (A × B)) := by
  classical
  exact Finset.univ.filter fun w => ∀ k, checksAt k = v → P (extendCorner L R v w) k = reported k

private theorem mem_feasiblePatches (v : Vertex G) (w : Bits (A × B)) :
    w ∈ feasiblePatches L R P checksAt reported v ↔
      ∀ k, checksAt k = v → P (extendCorner L R v w) k = reported k := by
  simp only [feasiblePatches, Finset.mem_filter, Finset.mem_univ, true_and]

private def minimumPatch (s : Finset (Bits (A × B))) : Bits (A × B) := by
  classical
  exact if h : s.Nonempty then (Finset.exists_min_image s HammingWeight h).choose else 0

/-- A fixed minimum-weight representative of the reported syndrome on one grid. -/
def leastMeasuredPatch (v : Vertex G) : Bits (A × B) :=
  minimumPatch (feasiblePatches L R P checksAt reported v)

theorem leastMeasuredPatch_congr (reported' : Bits I) (v : Vertex G)
    (h : ∀ k, checksAt k = v → reported k = reported' k) :
    leastMeasuredPatch L R P checksAt reported v = leastMeasuredPatch L R P checksAt reported' v := by
  have he : feasiblePatches L R P checksAt reported v = feasiblePatches L R P checksAt reported' v := by
    ext w
    rw [mem_feasiblePatches, mem_feasiblePatches]
    constructor
    · intro hw k hk
      exact (hw k hk).trans (h k hk)
    · intro hw k hk
      exact (hw k hk).trans (h k hk).symm
  exact congrArg minimumPatch he

theorem leastMeasuredPatch_spec (v : Vertex G) (hP : Function.Surjective P)
    (hloc : ∀ x k, P (extendCorner L R (checksAt k) (restrictCorner L R (checksAt k) x)) k = P x k) :
    let p := leastMeasuredPatch L R P checksAt reported v
    (∀ k, checksAt k = v → P (extendCorner L R v p) k = reported k) ∧
      ∀ w, (∀ k, checksAt k = v → P (extendCorner L R v w) k = reported k) → HammingWeight p ≤ HammingWeight w := by
  classical
  obtain ⟨x, hx⟩ := hP reported
  let s := feasiblePatches L R P checksAt reported v
  have hfeasible : s.Nonempty := by
    refine ⟨restrictCorner L R v x, (mem_feasiblePatches L R P checksAt reported v _).mpr ?_⟩
    intro k hk
    rw [← hk, hloc]
    exact congrFun hx k
  have h := (Finset.exists_min_image s HammingWeight hfeasible).choose_spec
  dsimp only
  unfold leastMeasuredPatch minimumPatch
  rw [dif_pos hfeasible]
  exact ⟨(mem_feasiblePatches L R P checksAt reported v _).mp h.1,
    fun w hw => h.2 w ((mem_feasiblePatches L R P checksAt reported v w).mpr hw)⟩

def measuredClassPatches (side : Bool) (j : Bool) : Bits (Face A B G) :=
  assemblePatches L R side j (leastMeasuredPatch L R P checksAt reported)

theorem restrictCorner_measuredClassPatches (side : Bool) (v : Vertex G) (hv : vertexColor v = side) :
    restrictCorner L R v (measuredClassPatches L R P checksAt reported side v.2.1) =
      leastMeasuredPatch L R P checksAt reported v :=
  restrictCorner_assemblePatches L R side (leastMeasuredPatch L R P checksAt reported) v hv

variable [Fintype I] [Fintype G] [DecidableEq A] [DecidableEq B]

private theorem sum_class_weights (side : Bool) (words : Bool → Bits (Face A B G)) (mass : Vertex G → ℝ)
    (h : ∀ v, vertexColor v = side → (HammingWeight (restrictCorner L R v (words v.2.1)) : ℝ) = mass v) :
    (HammingWeight (words false) : ℝ) + HammingWeight (words true) =
      ∑ v, if vertexColor v = side then mass v else 0 := by
  rw [← sum_cornerWeight_color_byClass L R side words]
  apply Finset.sum_congr rfl
  intro v _
  by_cases hv : vertexColor v = side
  · simpa only [if_pos hv] using h v hv
  · simp only [if_neg hv]

variable [Nonempty A]

/-- The hidden difference between the true error and the least reported
patches gives an initial assignment and the decoder's component budget. -/
theorem exists_initial_of_measuredPatches (side : Bool) (e : Bits (Face A B G))
    {CA : LinearCode Bit A} {CB : LinearCode Bit B} {ρ : ℝ}
    (hΔ : Fintype.card B = Fintype.card A) (hρ : 0 < ρ) (he : HasProductExpansion CA CB (ρ * Fintype.card A))
    (hP : Function.Surjective P)
    (hloc : ∀ x k, P (extendCorner L R (checksAt k) (restrictCorner L R (checksAt k) x)) k = P x k)
    (hlocal : ∀ u v, vertexColor v = side → (∀ k, checksAt k = v → P u k = 0) →
      restrictCorner L R v u ∈ (dualTensorCode CA CB).carrier) :
    let Δ : ℝ := Fintype.card A
    let t := HammingWeight (reported + P e)
    let patches := measuredClassPatches L R P checksAt reported side
    ∃ (b : Bool → Bits (Face A B G)) (h₀ : LineWords A B G),
      h₀.RespectsCodes CA CB ∧ h₀.wordOnColor L R side = e + patches false + b false ∧
      h₀.faceParity L R + (b false + b true) = patches false + patches true ∧
      (h₀.activeEdges.card : ℝ) + 2 * Δ * HammingWeight (patches false + patches true) ≤
        (4 / (ρ * Δ) + 4 * Δ) * HammingWeight e + 2 * Δ ^ 3 * t ∧
      (HammingWeight (b false) : ℝ) + HammingWeight (b true) ≤ Δ ^ 2 * t := by
  classical
  let Δ : ℝ := Fintype.card A
  let t := HammingWeight (reported + P e)
  let patches := measuredClassPatches L R P checksAt reported side
  let p := leastMeasuredPatch L R P checksAt reported
  let marked := nonzeroCheckVertices checksAt (reported + P e)
  let localError (v : Vertex G) := restrictCorner L R v e
  let bLocal (v : Vertex G) := if v ∈ marked then localError v + p v else 0
  let b (j : Bool) := assemblePatches L R side j bLocal
  let rest (j : Bool) := e + patches j + b j
  have hΔpos : 0 < Δ := by dsimp only [Δ]; exact_mod_cast Fintype.card_pos
  have hpos : 0 < ρ * Δ := mul_pos hρ hΔpos
  have hsize (w : Bits (A × B)) : (HammingWeight w : ℝ) ≤ Δ ^ 2 := by
    have h : (HammingWeight w : ℝ) ≤ (Fintype.card (A × B) : ℝ) := by
      exact_mod_cast Finset.card_le_univ (hammingSupport w)
    simpa only [Δ, Fintype.card_prod, Nat.cast_mul, hΔ, pow_two] using h
  have hgood (v : Vertex G) (hv : v ∉ marked) (k : I) (hk : checksAt k = v) : reported k = P e k := by
    have hzero : (reported + P e) k = 0 := by
      by_contra hn
      exact hv ((mem_nonzeroCheckVertices checksAt (reported + P e) v).mpr ⟨k, hk, hn⟩)
    simpa only [Pi.add_apply, add_assoc, bit_add_self, add_zero, zero_add] using congrArg (· + P e k) hzero
  have hp (v : Vertex G) := leastMeasuredPatch_spec L R P checksAt reported v hP hloc
  have hsmall (v : Vertex G) (hv : v ∉ marked) : (HammingWeight (p v) : ℝ) ≤ HammingWeight (localError v) := by
    apply Nat.cast_le.mpr
    apply (hp v).2
    intro k hk
    rw [hgood v hv k hk]
    simpa only [localError, hk] using hloc e k
  have hrestEq (v : Vertex G) (hv : vertexColor v = side) :
      restrictCorner L R v (rest v.2.1) = localError v + p v + bLocal v := by
    change localError v + restrictCorner L R v (patches v.2.1) + restrictCorner L R v (b v.2.1) = _
    rw [restrictCorner_measuredClassPatches L R P checksAt reported side v hv,
      restrictCorner_assemblePatches L R side bLocal v hv]
  have hrestIn (v : Vertex G) (hv : vertexColor v = side) :
      restrictCorner L R v (rest v.2.1) ∈ (dualTensorCode CA CB).carrier := by
    rw [hrestEq v hv]
    by_cases hm : v ∈ marked
    · rw [show bLocal v = localError v + p v by simp [bLocal, hm], binary_add_self]
      exact (dualTensorCode CA CB).carrier.zero_mem
    · rw [show bLocal v = 0 by simp [bLocal, hm], add_zero]
      let u := e + extendCorner L R v (p v)
      have hu : restrictCorner L R v u ∈ (dualTensorCode CA CB).carrier := by
        apply hlocal u v hv
        intro k hk
        change P (e + extendCorner L R v (p v)) k = 0
        rw [map_add, Pi.add_apply, (hp v).1 k hk, hgood v hm k hk, bit_add_self]
      change localError v + restrictCorner L R v (extendCorner L R v (p v)) ∈ _ at hu
      rwa [restrictCorner_extendCorner] at hu
  have hrestLocal (v : Vertex G) (hv : vertexColor v = side) :
      (HammingWeight (restrictCorner L R v (rest v.2.1)) : ℝ) ≤ 2 * HammingWeight (localError v) := by
    rw [hrestEq v hv]
    by_cases hm : v ∈ marked
    · rw [show bLocal v = localError v + p v by simp [bLocal, hm], binary_add_self]
      simp
    · rw [show bLocal v = 0 by simp [bLocal, hm], add_zero, two_mul]
      have h : (HammingWeight (localError v + p v) : ℝ) ≤
          (HammingWeight (localError v) : ℝ) + HammingWeight (p v) := by
        exact_mod_cast HammingWeight_add_le (localError v) (p v)
      exact h.trans (add_le_add le_rfl (hsmall v hm))
  have hmarked : Δ ^ 2 * (marked.card : ℝ) ≤ Δ ^ 2 * t := by
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg Δ)
    exact_mod_cast card_nonzeroCheckVertices_le checksAt (reported + P e)
  have hbMass : (HammingWeight (b false) : ℝ) + HammingWeight (b true) ≤ Δ ^ 2 * t := by
    rw [sum_class_weights L R side b (fun v => HammingWeight (bLocal v)) (by
      intro v hv; rw [show b v.2.1 = assemblePatches L R side v.2.1 bLocal from rfl, restrictCorner_assemblePatches L R side bLocal v hv])]
    calc
      _ ≤ ∑ v, Δ ^ 2 * activeIndicator marked v := by
        apply Finset.sum_le_sum
        intro v _
        by_cases hv : vertexColor v = side
        · by_cases hm : v ∈ marked
          · simpa only [if_pos hv, activeIndicator, if_pos hm, mul_one] using hsize (bLocal v)
          · simp [hv, hm, bLocal, activeIndicator]
        · rw [if_neg hv]
          exact mul_nonneg (sq_nonneg Δ) (activeIndicator_nonneg _ _)
      _ = Δ ^ 2 * marked.card := by rw [← Finset.mul_sum, sum_activeIndicator]
      _ ≤ _ := hmarked
  have hpMass : (HammingWeight (patches false) : ℝ) + HammingWeight (patches true) ≤
      2 * HammingWeight e + Δ ^ 2 * t := by
    rw [sum_class_weights L R side patches (fun v => HammingWeight (p v)) (by
      intro v hv; exact congrArg (fun w => (HammingWeight w : ℝ))
        (restrictCorner_measuredClassPatches L R P checksAt reported side v hv))]
    calc
      _ ≤ ∑ v, ((if vertexColor v = side then (HammingWeight (localError v) : ℝ) else 0) +
          Δ ^ 2 * activeIndicator marked v) := by
        apply Finset.sum_le_sum
        intro v _
        by_cases hv : vertexColor v = side
        · by_cases hm : v ∈ marked
          · simpa only [if_pos hv, activeIndicator, if_pos hm, mul_one] using
              (hsize (p v)).trans (le_add_of_nonneg_left (Nat.cast_nonneg (HammingWeight (localError v))))
          · simpa only [if_pos hv, activeIndicator, if_neg hm, mul_zero, add_zero] using hsmall v hm
        · simpa only [if_neg hv, zero_add] using mul_nonneg (sq_nonneg Δ) (activeIndicator_nonneg marked v)
      _ = 2 * HammingWeight e + Δ ^ 2 * marked.card := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, sum_activeIndicator]
        dsimp only [localError]
        rw [sum_cornerWeight_color]
      _ ≤ _ := add_le_add le_rfl hmarked
  have hrestMass : (HammingWeight (rest false) : ℝ) + HammingWeight (rest true) ≤ 4 * HammingWeight e := by
    rw [← sum_cornerWeight_color_byClass L R side rest]
    calc
      _ ≤ ∑ v, (2 : ℝ) * (if vertexColor v = side then (HammingWeight (localError v) : ℝ) else 0) := by
        apply Finset.sum_le_sum
        intro v _
        by_cases hv : vertexColor v = side
        · simpa only [if_pos hv] using hrestLocal v hv
        · simp only [if_neg hv, mul_zero, le_refl]
      _ = _ := by
        rw [← Finset.mul_sum]
        dsimp only [localError]
        rw [sum_cornerWeight_color]
        ring
  obtain ⟨h₀, hcodes, hread, hpar, he0⟩ := LineWords.exists_initial_of_classWords L R side rest hpos he hrestIn
  have hparity : h₀.faceParity L R + (b false + b true) = patches false + patches true := by
    rw [hpar]
    dsimp only [rest]
    have hsum : (e + patches false + b false) + (e + patches true + b true) + (b false + b true) =
        (patches false + patches true) + ((e + e) + ((b false + b false) + (b true + b true))) := by abel
    rw [hsum]
    simp only [binary_add_self, add_zero]
  have hpSum : (HammingWeight (patches false + patches true) : ℝ) ≤ 2 * HammingWeight e + Δ ^ 2 * t := by
    have h : (HammingWeight (patches false + patches true) : ℝ) ≤
        (HammingWeight (patches false) : ℝ) + HammingWeight (patches true) := by
      exact_mod_cast HammingWeight_add_le (patches false) (patches true)
    exact h.trans hpMass
  refine ⟨b, h₀, hcodes, hread, hparity, ?_, hbMass⟩
  calc
    _ ≤ 4 * HammingWeight e / (ρ * Δ) + 2 * Δ * (2 * HammingWeight e + Δ ^ 2 * t) :=
      add_le_add (he0.trans (div_le_div_of_nonneg_right hrestMass hpos.le))
        (mul_le_mul_of_nonneg_left hpSum (by positivity))
    _ = _ := by field_simp [hρ.ne', hΔpos.ne'] <;> ring

end

end QLDPCEncoding.Tanner
