import QLDPCEncoding.TannerDefect
import QLDPCEncoding.TannerMaskedWords
import QLDPCEncoding.RecoveryEstimates

/-!
# Improving vertices for the visible mismatch

At a vertex the admissible changes are the extended sums of a row array
and a column array. Outside the improving vertices, masking by the
visible mismatch retains half the weight of each tested change.
-/

namespace QLDPCEncoding.Tanner

open QEC.Coding QEC.Coding.QuantumTanner
open scoped BigOperators

noncomputable section

variable {A B G : Type} [Group G] [Fintype A] [Fintype B] [Fintype G]
  [DecidableEq A] [DecidableEq B] [DecidableEq G]
  (L : PairedLabels A G) (R : PairedLabels B G)

/-- The vertices with an admissible move that lowers the visible weight. -/
def improvingVertices (CA : LinearCode Bit A) (CB : LinearCode Bit B) (z : Bits (Face A B G)) : Finset (Vertex G) := by
  classical
  exact Finset.univ.filter fun v => ∃ w ∈ (dualTensorCode CA CB).carrier,
    HammingWeight (z + extendCorner L R v w) < HammingWeight z

theorem mem_improvingVertices {CA : LinearCode Bit A} {CB : LinearCode Bit B} {z : Bits (Face A B G)}
    {v : Vertex G} : v ∈ improvingVertices L R CA CB z ↔ ∃ w ∈ (dualTensorCode CA CB).carrier,
      HammingWeight (z + extendCorner L R v w) < HammingWeight z := by
  simp only [improvingVertices, Finset.mem_filter, Finset.mem_univ, true_and]

private theorem nonimproving_corner_weight {CA : LinearCode Bit A} {CB : LinearCode Bit B}
    {z : Bits (Face A B G)} {v : Vertex G} (hv : v ∉ improvingVertices L R CA CB z)
    {w : Bits (A × B)} (hw : w ∈ (dualTensorCode CA CB).carrier) :
    (HammingWeight w : ℝ) ≤ 2 * (HammingWeight (maskWord (restrictCorner L R v z) w) : ℝ) := by
  apply weight_corner_le_two_mul_maskWeight L R
  exact le_of_not_gt (fun h => hv ((mem_improvingVertices L R).mpr ⟨w, hw, h⟩))

namespace LineWords

variable (h : LineWords A B G)

private theorem nonimproving_leftWeight {CA : LinearCode Bit A} {CB : LinearCode Bit B}
    (hc : h.RespectsCodes CA CB) (z : Bits (Face A B G)) (e : LeftEdge A G)
    (hv : leftEnd L false e ∉ improvingVertices L R CA CB z) :
    (HammingWeight (h.left e) : ℝ) ≤ 2 * (HammingWeight ((h.maskAtZeros L R z).left e) : ℝ) := by
  let v := leftEnd L false e
  let w := rowExtension e.2.1 (h.left e)
  have hm : maskWord (restrictCorner L R v z) w = rowExtension e.2.1 ((h.maskAtZeros L R z).left e) := by
    funext ⟨a, b⟩
    by_cases ha : a = e.2.1
    · subst a
      simp [maskWord, restrictCorner, w, rowExtension, v, maskAtZeros]
    · simp [maskWord, w, rowExtension, ha]
  have hle := nonimproving_corner_weight L R hv (rowExtension_mem_dualTensor e.2.1 (h.left e) (hc.1 e))
  change (HammingWeight w : ℝ) ≤ 2 * (HammingWeight (maskWord (restrictCorner L R v z) w) : ℝ) at hle
  rw [hm] at hle
  simpa only [w, rowExtension_weight] using hle

private theorem nonimproving_rightWeight {CA : LinearCode Bit A} {CB : LinearCode Bit B}
    (hc : h.RespectsCodes CA CB) (z : Bits (Face A B G)) (e : RightEdge B G)
    (hv : rightEnd R false e ∉ improvingVertices L R CA CB z) :
    (HammingWeight (h.right e) : ℝ) ≤ 2 * (HammingWeight ((h.maskAtZeros L R z).right e) : ℝ) := by
  let v := rightEnd R false e
  let w := columnExtension e.2.1 (h.right e)
  have hm : maskWord (restrictCorner L R v z) w = columnExtension e.2.1 ((h.maskAtZeros L R z).right e) := by
    funext ⟨a, b⟩
    by_cases hb : b = e.2.1
    · subst b
      simp [maskWord, restrictCorner, w, columnExtension, v, maskAtZeros]
    · simp [maskWord, w, columnExtension, hb]
  have hle := nonimproving_corner_weight L R hv (columnExtension_mem_dualTensor e.2.1 (h.right e) (hc.2 e))
  change (HammingWeight w : ℝ) ≤ 2 * (HammingWeight (maskWord (restrictCorner L R v z) w) : ℝ) at hle
  rw [hm] at hle
  simpa only [w, columnExtension_weight] using hle

private theorem nonimproving_edgeWeight {CA : LinearCode Bit A} {CB : LinearCode Bit B}
    (hc : h.RespectsCodes CA CB) (z : Bits (Face A B G)) (e : Edge A B G)
    (hv : edgeEnd L R false e ∉ improvingVertices L R CA CB z) :
    (h.edgeWeight e : ℝ) ≤ 2 * ((h.maskAtZeros L R z).edgeWeight e : ℝ) := by
  rcases e with e | e
  · exact nonimproving_leftWeight L R h hc z e hv
  · exact nonimproving_rightWeight L R h hc z e hv

private theorem activeIndicator_mono {I : Type*} [DecidableEq I] {s t : Finset I} (hst : s ⊆ t) (e : I) :
    activeIndicator s e ≤ activeIndicator t e := by
  by_cases he : e ∈ s
  · simp [activeIndicator, he, hst he]
  · simpa [activeIndicator, he] using activeIndicator_nonneg t e

private theorem degree_mono {s t : Finset (Edge A B G)} (hst : s ⊆ t) (v : Vertex G) :
    activeDegree L R s v ≤ activeDegree L R t v := by
  unfold activeDegree leftCount rightCount
  exact add_le_add (Finset.sum_le_sum fun _ _ => activeIndicator_mono hst _)
    (Finset.sum_le_sum fun _ _ => activeIndicator_mono hst _)

private theorem parallel_mono {s t : Finset (Edge A B G)} (hst : s ⊆ t) (e : Edge A B G) :
    parallelCount L R s e ≤ parallelCount L R t e := by
  cases e <;> exact Finset.sum_le_sum fun _ _ => activeIndicator_mono hst _

private theorem opposite_mono {s t : Finset (Edge A B G)} (hst : s ⊆ t) (v : Vertex G) :
    oppositeCount L R s v ≤ oppositeCount L R t v := by
  unfold oppositeCount
  exact Finset.sum_le_sum fun _ _ => Finset.sum_le_sum fun _ _ =>
    add_le_add (activeIndicator_mono hst _) (activeIndicator_mono hst _)

private theorem masked_parity_le (noise : Bits (Face A B G)) (p : Face A B G) :
    let z := h.faceParity L R + noise
    bitIndicator ((h.maskAtZeros L R z).faceParity L R p) ≤ bitIndicator (noise p) := by
  dsimp only
  rw [maskAtZeros_faceParity]
  by_cases hp : h.faceParity L R p + noise p = 0
  · have hbit : h.faceParity L R p = noise p := by
      have he := congrArg (· + noise p) hp
      simpa only [add_assoc, bit_add_self, add_zero, zero_add] using he
    simp [maskWord, hp, hbit, bit_add_self]
  · simpa [maskWord, hp, bitIndicator] using bitIndicator_nonneg (noise p)

private theorem masked_edgeUpper (noise : Bits (Face A B G)) (e : Edge A B G) :
    let z := h.faceParity L R + noise
    ((h.maskAtZeros L R z).edgeWeight e : ℝ) ≤ parallelCount L R h.activeEdges e +
      (∑ i : Bool, activeDegree L R h.activeEdges (edgeEnd L R i e)) + edgeFaceWeight L R noise e := by
  dsimp only
  let m := h.maskAtZeros L R (h.faceParity L R + noise)
  have hsub := h.maskAtZeros_activeEdges_subset L R (h.faceParity L R + noise)
  have hpar : edgeFaceWeight L R (m.faceParity L R) e ≤ edgeFaceWeight L R noise e := by
    cases e <;> exact Finset.sum_le_sum fun _ _ => masked_parity_le L R h noise _
  exact (m.edgeWeight_le_parallel_and_endpoints_add_defect L R e).trans
    (add_le_add (add_le_add (parallel_mono L R hsub e) (Finset.sum_le_sum fun _ _ => degree_mono L R hsub _)) hpar)

private theorem masked_cornerUpper (noise : Bits (Face A B G)) (v : Vertex G) :
    let z := h.faceParity L R + noise
    (HammingWeight ((h.maskAtZeros L R z).cornerWord L R v) : ℝ) ≤
      oppositeCount L R h.activeEdges v + cornerFaceWeight L R noise v := by
  dsimp only
  let m := h.maskAtZeros L R (h.faceParity L R + noise)
  have hsub := h.maskAtZeros_activeEdges_subset L R (h.faceParity L R + noise)
  have hpar : cornerFaceWeight L R (m.faceParity L R) v ≤ cornerFaceWeight L R noise v :=
    Finset.sum_le_sum fun _ _ => Finset.sum_le_sum fun _ _ => masked_parity_le L R h noise _
  exact (m.cornerWeight_le_oppositeCount_add_defect L R v).trans (add_le_add (opposite_mono L R hsub v) hpar)

end LineWords

private def meetsIndicator (W : Finset (Vertex G)) (e : Edge A B G) : ℝ := by
  classical
  exact if ∃ i : Bool, edgeEnd L R i e ∈ W then 1 else 0

private theorem degree_le_two_degree (s : Finset (Edge A B G)) (hΔ : Fintype.card B = Fintype.card A)
    (v : Vertex G) : activeDegree L R s v ≤ 2 * (Fintype.card A : ℝ) := by
  simpa only [activeDegree, hΔ, ← two_mul] using add_le_add (leftCount_bounds L s v).2 (rightCount_bounds R s v).2

private theorem sum_meetsIndicator_le (s : Finset (Edge A B G)) (W : Finset (Vertex G))
    (hΔ : Fintype.card B = Fintype.card A) :
    (∑ e : ↥s, meetsIndicator L R W e.val) ≤ 2 * (Fintype.card A : ℝ) * W.card := by
  classical
  have he (e : Edge A B G) : meetsIndicator L R W e ≤ ∑ i : Bool, activeIndicator W (edgeEnd L R i e) := by
    unfold meetsIndicator
    split
    · rename_i h
      obtain ⟨i, hi⟩ := h
      have hsum := Finset.single_le_sum (f := fun i : Bool => activeIndicator W (edgeEnd L R i e))
        (fun _ _ => activeIndicator_nonneg _ _) (Finset.mem_univ i)
      simpa only [activeIndicator, if_pos hi] using hsum
    · exact Finset.sum_nonneg fun _ _ => activeIndicator_nonneg _ _
  calc
    _ ≤ ∑ e : ↥s, ∑ i : Bool, activeIndicator W (edgeEnd L R i e.val) := Finset.sum_le_sum fun e _ => he e.val
    _ = ∑ v, activeDegree L R s v * activeIndicator W v := by
      simp_rw [← sum_incident_values L R _ (activeIndicator W)]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro v _
      rw [← Finset.sum_mul, sum_active_incidence]
    _ ≤ ∑ v, (2 * (Fintype.card A : ℝ)) * activeIndicator W v :=
      Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_right (degree_le_two_degree L R s hΔ v)
        (activeIndicator_nonneg W v)
    _ = _ := by rw [← Finset.mul_sum, sum_activeIndicator]

private theorem sum_improving_degree_sq_le (s : Finset (Edge A B G)) (W : Finset (Vertex G))
    (hΔ : Fintype.card B = Fintype.card A) :
    (∑ v, activeDegree L R s v ^ 2 * activeIndicator W v) ≤ 4 * (Fintype.card A : ℝ) ^ 2 * W.card := by
  calc
    _ ≤ ∑ v, (2 * (Fintype.card A : ℝ)) ^ 2 * activeIndicator W v := by
      apply Finset.sum_le_sum
      intro v _
      exact mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (activeDegree_nonneg L R s v) (degree_le_two_degree L R s hΔ v) 2)
        (activeIndicator_nonneg W v)
    _ = _ := by
      rw [← Finset.mul_sum, sum_activeIndicator]
      ring

namespace LineWords

variable [Nonempty A] [Nonempty B]

/-- The manuscript's improving-vertex estimate at half the product-expansion parameter. -/
theorem locallyMinimal_improvement_incidence (h : LineWords A B G) (noise : Bits (Face A B G))
    {CA : LinearCode Bit A} {CB : LinearCode Bit B} {ρ lam : ℝ}
    (hc : h.RespectsCodes CA CB) (hm : h.LocallyLineMinimal L R CA CB)
    (he : HasProductExpansion CA CB (ρ * Fintype.card A))
    (hΔ : Fintype.card B = Fintype.card A) (hρ : 0 < ρ) (hlam : 0 ≤ lam)
    (hL : WalkNormBound (leftSteps L) lam) (hR : WalkNormBound (rightSteps R) lam) :
    let a := ρ / 2
    let z := h.faceParity L R + noise
    spectralMargin a lam * h.activeEdges.card ≤
      quadraticCoefficient a (Fintype.card A) * (h.activeEdges.card : ℝ) ^ 2 / Fintype.card G +
      (2 * a ^ 2 + 4 * a) * Fintype.card A * (improvingVertices L R CA CB z).card +
      (4 * a + 8) * (HammingWeight noise : ℝ) / Fintype.card A := by
  classical
  let a := ρ / 2
  let Δ : ℝ := Fintype.card A
  let z := h.faceParity L R + noise
  let I := improvingVertices L R CA CB z
  let s := h.activeEdges
  let m := h.maskAtZeros L R z
  let u (e : ↥s) := edgeFaceWeight L R noise e.val + a * Δ * meetsIndicator L R I e.val
  let w (v : Vertex G) := cornerFaceWeight L R noise v + a * Δ * activeDegree L R s v * activeIndicator I v
  have ha : 0 < a := by dsimp [a]; positivity
  have hd : 0 < Δ := by dsimp [Δ]; exact_mod_cast Fintype.card_pos
  have hp : 0 ≤ ρ * (Fintype.card A : ℝ) := mul_nonneg hρ.le hd.le
  have hscale : ρ * (Fintype.card A : ℝ) = 2 * (a * Δ) := by dsimp [a, Δ]; ring
  have hEdge (e : ↥s) : a * Δ ≤ parallelCount L R s e.val +
      (∑ i : Bool, activeDegree L R s (edgeEnd L R i e.val)) + u e := by
    by_cases hb : ∃ i : Bool, edgeEnd L R i e.val ∈ I
    · have hp₀ : 0 ≤ parallelCount L R s e.val := by
        rcases e.val with e' | e' <;> exact Finset.sum_nonneg fun _ _ => activeIndicator_nonneg _ _
      have hv₀ : 0 ≤ ∑ i : Bool, activeDegree L R s (edgeEnd L R i e.val) :=
        Finset.sum_nonneg fun _ _ => activeDegree_nonneg L R s _
      have he₀ : 0 ≤ edgeFaceWeight L R noise e.val := by
        rcases e.val with e' | e' <;> exact Finset.sum_nonneg fun _ _ => bitIndicator_nonneg _
      simp only [u, meetsIndicator, if_pos hb, mul_one]
      linarith only [hp₀, hv₀, he₀]
    · have hv : edgeEnd L R false e.val ∉ I := fun hv => hb ⟨false, hv⟩
      have hlow := h.activeEdgeWeight_ge hc he hp e
      have hm' : (h.edgeWeight e.val : ℝ) ≤ 2 * (m.edgeWeight e.val : ℝ) :=
        nonimproving_edgeWeight L R h hc z e.val hv
      rw [hscale] at hlow
      have hsize : a * Δ ≤ (m.edgeWeight e.val : ℝ) := by linarith only [hlow, hm']
      simpa only [u, meetsIndicator, if_neg hb, mul_zero, add_zero] using
        hsize.trans (masked_edgeUpper L R h noise e.val)
  have hVertex (v : Vertex G) : a * Δ * activeDegree L R s v ≤ oppositeCount L R s v + w v := by
    by_cases hb : v ∈ I
    · have ho : 0 ≤ oppositeCount L R s v := by
        unfold oppositeCount
        exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
          add_nonneg (activeIndicator_nonneg _ _) (activeIndicator_nonneg _ _)
      have hq : 0 ≤ cornerFaceWeight L R noise v :=
        Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => bitIndicator_nonneg _
      simp only [w, activeIndicator, if_pos hb, mul_one]
      linarith only [ho, hq]
    · have hlow := h.cornerWeight_ge L R hc hm he hp v
      have hm' := nonimproving_corner_weight L R hb (h.cornerWord_mem_rowColumnSum L R hc v)
      rw [← h.maskAtZeros_cornerWord L R z v] at hm'
      rw [hscale] at hlow
      have hsize : a * Δ * activeDegree L R s v ≤ (HammingWeight (m.cornerWord L R v) : ℝ) := by
        linarith only [hlow, hm']
      simpa only [w, activeIndicator, if_neg hb, mul_zero, add_zero] using
        hsize.trans (masked_cornerUpper L R h noise v)
  have hinc := incidence_on_faces L R s hΔ ha hlam hL hR u w hEdge hVertex
  have hEdgeTerms : (∑ e, u e) = (∑ e : ↥s, edgeFaceWeight L R noise e.val) +
      a * Δ * (∑ e : ↥s, meetsIndicator L R I e.val) := by
    simp only [u, Finset.sum_add_distrib, Finset.mul_sum]
  have hVertexTerms : (∑ v, activeDegree L R s v * w v) =
      (∑ v, activeDegree L R s v * cornerFaceWeight L R noise v) +
      a * Δ * (∑ v, activeDegree L R s v ^ 2 * activeIndicator I v) := by
    simp only [w, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro v _
    ring
  rw [hEdgeTerms, hVertexTerms] at hinc
  exact improving_vertices_of_incidence ha hd (sum_activeEdgeFaceWeight_le L R s noise)
    (sum_degree_mul_cornerFaceWeight_le L R s noise hΔ) (sum_meetsIndicator_le L R s I hΔ)
    (sum_improving_degree_sq_le L R s I hΔ) hinc

end LineWords

end

end QLDPCEncoding.Tanner
