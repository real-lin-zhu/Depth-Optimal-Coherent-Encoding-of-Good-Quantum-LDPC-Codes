import QLDPCEncoding.TannerPatches

/-!
# Counting faces with nonzero parity

Every face contributes to exactly four edge allowances and four corner
allowances. Charging these incidences in the local bounds gives the
true-defect inequality used for recovery and small-error soundness.
-/

namespace QLDPCEncoding.Tanner

open QEC.Coding
open scoped BigOperators

noncomputable section

variable {A B G : Type} [Group G] [Fintype A] [Fintype B] [Fintype G]
  [DecidableEq A] [DecidableEq B] [DecidableEq G]
  (L : PairedLabels A G) (R : PairedLabels B G)

namespace LineWords

private theorem cornerFaceWeight_eq (d : Bits (Face A B G)) (v : Vertex G) :
    cornerFaceWeight L R d v = (HammingWeight (restrictCorner L R v d) : ℝ) := by
  rw [weight_eq_sum, Fintype.sum_prod_type]
  rfl

theorem sum_cornerFaceWeight (d : Bits (Face A B G)) :
    (∑ v, cornerFaceWeight L R d v) = 4 * (HammingWeight d : ℝ) := by
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, cornerFaceWeight_eq, sum_cornerWeight_class]
  ring

theorem sum_edgeFaceWeight (d : Bits (Face A B G)) :
    (∑ e, edgeFaceWeight L R d e) = 4 * (HammingWeight d : ℝ) := by
  have hL (j : Bool) : (∑ a : A, ∑ g : G, ∑ b : B,
      bitIndicator (d (faceAt L R (false, j, g) a b))) = HammingWeight d := by
    rw [Finset.sum_comm]
    change (∑ g : G, cornerFaceWeight L R d (false, j, g)) = _
    simp only [cornerFaceWeight_eq, sum_cornerWeight_class]
  have hR (i : Bool) : (∑ b : B, ∑ g : G, ∑ a : A,
      bitIndicator (d (faceAt L R (i, false, g) a b))) = HammingWeight d := by
    rw [Finset.sum_comm]
    have hg (g : G) : (∑ b : B, ∑ a : A, bitIndicator (d (faceAt L R (i, false, g) a b))) =
        cornerFaceWeight L R d (i, false, g) := Finset.sum_comm
    simp only [hg, cornerFaceWeight_eq, sum_cornerWeight_class]
  simp only [Fintype.sum_sum_type, Fintype.sum_prod_type, edgeFaceWeight, Sum.elim_inl, Sum.elim_inr]
  change (∑ j : Bool, ∑ a : A, ∑ g : G, ∑ b : B, bitIndicator (d (faceAt L R (false, j, g) a b))) +
    (∑ i : Bool, ∑ b : B, ∑ g : G, ∑ a : A, bitIndicator (d (faceAt L R (i, false, g) a b))) = _
  simp only [hL, hR, Fintype.sum_bool]
  ring

theorem sum_activeEdgeFaceWeight_le (s : Finset (Edge A B G)) (d : Bits (Face A B G)) :
    (∑ e : ↥s, edgeFaceWeight L R d e.val) ≤ 4 * (HammingWeight d : ℝ) := by
  rw [sum_active_mul, ← sum_edgeFaceWeight L R d]
  apply Finset.sum_le_sum
  intro e _
  have he : 0 ≤ edgeFaceWeight L R d e := by
    cases e <;> exact Finset.sum_nonneg fun _ _ => bitIndicator_nonneg _
  exact mul_le_of_le_one_left he (activeIndicator_le_one s e)

theorem sum_degree_mul_cornerFaceWeight_le (s : Finset (Edge A B G)) (d : Bits (Face A B G))
    (hΔ : Fintype.card B = Fintype.card A) :
    (∑ v, activeDegree L R s v * cornerFaceWeight L R d v) ≤
      8 * Fintype.card A * (HammingWeight d : ℝ) := by
  calc
    _ ≤ ∑ v, (2 * Fintype.card A : ℝ) * cornerFaceWeight L R d v := by
      apply Finset.sum_le_sum
      intro v _
      have hd : activeDegree L R s v ≤ 2 * (Fintype.card A : ℝ) := by
        simpa only [activeDegree, hΔ, ← two_mul] using
          add_le_add (leftCount_bounds L s v).2 (rightCount_bounds R s v).2
      exact mul_le_mul_of_nonneg_right hd (by rw [cornerFaceWeight_eq]; positivity)
    _ = _ := by
      rw [← Finset.mul_sum, sum_cornerFaceWeight]
      ring

variable [Nonempty A] [Nonempty B]

/-- The true-defect inequality at the distance product-expansion parameter. -/
theorem locallyMinimal_defect_incidence (h : LineWords A B G)
    {CA : LinearCode Bit A} {CB : LinearCode Bit B} {ρ lam : ℝ}
    (hc : h.RespectsCodes CA CB) (hm : h.LocallyLineMinimal L R CA CB)
    (he : HasProductExpansion CA CB (ρ * Fintype.card A))
    (hΔ : Fintype.card B = Fintype.card A) (hρ : 0 < ρ) (hlam : 0 ≤ lam)
    (hL : WalkNormBound (leftSteps L) lam) (hR : WalkNormBound (rightSteps R) lam) :
    spectralMargin ρ lam * h.activeEdges.card ≤
      quadraticCoefficient ρ (Fintype.card A) * (h.activeEdges.card : ℝ) ^ 2 / Fintype.card G +
      (4 * ρ + 8) * (HammingWeight (h.faceParity L R) : ℝ) / Fintype.card A := by
  let d := h.faceParity L R
  have hΔpos : (0 : ℝ) < Fintype.card A := by exact_mod_cast Fintype.card_pos
  have hpos : 0 ≤ ρ * (Fintype.card A : ℝ) := mul_nonneg hρ.le hΔpos.le
  have hinc := incidence_on_faces L R h.activeEdges hΔ hρ hlam hL hR
    (fun e => edgeFaceWeight L R d e.val) (cornerFaceWeight L R d)
    (fun e => (h.activeEdgeWeight_ge hc he hpos e).trans (h.edgeWeight_le_parallel_and_endpoints_add_defect L R e.val))
    (fun v => (h.cornerWeight_ge L R hc hm he hpos v).trans (h.cornerWeight_le_oppositeCount_add_defect L R v))
  have hEdges := mul_le_mul_of_nonneg_left (sum_activeEdgeFaceWeight_le L R h.activeEdges d)
    (div_nonneg hρ.le hΔpos.le)
  have hCorners := div_le_div_of_nonneg_right (sum_degree_mul_cornerFaceWeight_le L R h.activeEdges d hΔ)
    (sq_nonneg (Fintype.card A : ℝ))
  refine hinc.trans ((add_le_add (add_le_add le_rfl hEdges) hCorners).trans_eq ?_)
  dsimp only [d]
  field_simp [hΔpos.ne'] <;> ring

end LineWords

end

end QLDPCEncoding.Tanner
