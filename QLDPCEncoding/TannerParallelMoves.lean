import QLDPCEncoding.TannerImprovement
import QLDPCEncoding.TannerMoves
import QLDPCEncoding.TannerParallelGrids

/-!
# The visible update of a parallel decoder round

Changes supported on disjoint grids have additive weight decreases. The
four-class selection and the first improving move from the fixed order
therefore give the required decrease on the actual visible word.
-/

namespace QLDPCEncoding.Tanner

open QEC.Coding
open scoped BigOperators

noncomputable section

theorem weight_add_add_of_disjoint {I : Type*} [Fintype I] [DecidableEq I] (z u v : Bits I)
    (h : Disjoint (hammingSupport u) (hammingSupport v)) :
    HammingWeight (z + u + v) + HammingWeight z = HammingWeight (z + u) + HammingWeight (z + v) := by
  have hr : (HammingWeight (z + u + v) : ℝ) + HammingWeight z =
      (HammingWeight (z + u) : ℝ) + HammingWeight (z + v) := by
    simp only [LineWords.weight_eq_sum, ← Finset.sum_add_distrib, Pi.add_apply]
    apply Finset.sum_congr rfl
    intro i _
    by_cases hu : u i = 0
    · simp only [hu, add_zero, add_comm]
    · have hv : v i = 0 := by
        by_contra hn
        have hui : i ∈ hammingSupport u := by simp [hammingSupport, hu]
        have hvi : i ∈ hammingSupport v := by simp [hammingSupport, hn]
        exact Finset.disjoint_left.mp h hui hvi
      simp only [hv, add_zero]
  exact_mod_cast hr

theorem improvement_iff_add_disjoint {I : Type*} [Fintype I] [DecidableEq I] (z u v : Bits I)
    (h : Disjoint (hammingSupport u) (hammingSupport v)) :
    HammingWeight (z + u + v) < HammingWeight (z + u) ↔ HammingWeight (z + v) < HammingWeight z := by
  have he := weight_add_add_of_disjoint z u v h
  omega

private theorem disjoint_batch_weight_drop {I V : Type*} [Fintype I] [DecidableEq I] [DecidableEq V]
    (patch : V → Bits I) (s : Finset V) (z : Bits I)
    (hdis : (s : Set V).PairwiseDisjoint (fun v => hammingSupport (patch v)))
    (himp : ∀ v ∈ s, HammingWeight (z + patch v) < HammingWeight z) :
    HammingWeight (z + ∑ v ∈ s, patch v) + s.card ≤ HammingWeight z := by
  induction s using Finset.induction_on generalizing z with
  | empty => simp
  | @insert v s hv ih =>
    have hv' := himp v (Finset.mem_insert_self v s)
    have hd : (s : Set V).PairwiseDisjoint (fun v => hammingSupport (patch v)) :=
      fun u hu w hw hne => hdis (Finset.mem_insert_of_mem hu) (Finset.mem_insert_of_mem hw) hne
    have hp (u : V) (hu : u ∈ s) : HammingWeight (z + patch v + patch u) < HammingWeight (z + patch v) := by
      have hne : v ≠ u := fun h => hv (by simpa only [h] using hu)
      have h := hdis (Finset.mem_insert_self v s) (Finset.mem_insert_of_mem hu) hne
      exact (improvement_iff_add_disjoint z (patch v) (patch u) h).mpr (himp u (Finset.mem_insert_of_mem hu))
    have hs := ih (z + patch v) hd hp
    rw [Finset.sum_insert hv, Finset.card_insert_of_notMem hv, ← add_assoc z (patch v) (∑ x ∈ s, patch x)]
    omega

variable {A B G : Type} [Group G] [Fintype A] [Fintype B] [Fintype G]
  [DecidableEq A] [DecidableEq B] [DecidableEq G]
  (L : PairedLabels A G) (R : PairedLabels B G) {CA : LinearCode Bit A} {CB : LinearCode Bit B}

/-- An update can change the improvement test only on intersecting grids. -/
theorem improving_afterMove_iff_of_notNeighbor (m : VertexMove (G := G) CA CB) (z : Bits (Face A B G))
    (v : Vertex G) (hv : v ∉ gridNeighbors L R m.vertex) :
    v ∈ improvingVertices L R CA CB (z + m.effect L R) ↔ v ∈ improvingVertices L R CA CB z := by
  have hg : Disjoint (gridFaces L R m.vertex) (gridFaces L R v) := by
    apply Finset.disjoint_left.mpr
    intro p hp hq
    exact hv ((mem_gridNeighbors L R m.vertex v).mpr (Or.inr ⟨p, Finset.mem_inter.mpr ⟨hp, hq⟩⟩))
  simp only [mem_improvingVertices]
  refine exists_congr fun w => and_congr_right fun _ => improvement_iff_add_disjoint z (m.effect L R)
    (extendCorner L R v w) ?_
  exact hg.mono (hammingSupport_extendCorner_subset_grid L R m.vertex _) (hammingSupport_extendCorner_subset_grid L R v w)

private def firstImprovingMove (allowed : List (VertexMove (G := G) CA CB)) (z : Bits (Face A B G))
    (v : Vertex G) : Option (VertexMove (G := G) CA CB) :=
  allowed.find? fun m => decide (m.vertex = v ∧ HammingWeight (z + m.effect L R) < HammingWeight z)

def parallelMoveAt (allowed : List (VertexMove (G := G) CA CB)) (z : Bits (Face A B G))
    (v : Vertex G) : VertexMove (G := G) CA CB :=
  (firstImprovingMove L R allowed z v).getD ⟨v, 0, 0⟩

private theorem parallelMoveAt_spec (allowed : List (VertexMove (G := G) CA CB)) (hwhole : ∀ m, m ∈ allowed)
    (z : Bits (Face A B G)) {v : Vertex G} (hv : v ∈ improvingVertices L R CA CB z) :
    let m := parallelMoveAt L R allowed z v
    m.vertex = v ∧ HammingWeight (z + m.effect L R) < HammingWeight z := by
  obtain ⟨w, hw, himp⟩ := (mem_improvingVertices L R).mp hv
  obtain ⟨m, hm, he⟩ := VertexMove.exists_effect_at L R v hw
  cases hf : firstImprovingMove L R allowed z v with
  | none =>
    have h : allowed.find? (fun x => decide (x.vertex = v ∧ HammingWeight (z + x.effect L R) < HammingWeight z)) =
        none := hf
    have hnone := (List.find?_eq_none.mp h) m (hwhole m)
    simp [hm, he] at hnone
    exact (not_lt_of_ge hnone himp).elim
  | some k =>
    have h : allowed.find? (fun x => decide (x.vertex = v ∧ HammingWeight (z + x.effect L R) < HammingWeight z)) =
        some k := hf
    have hs := List.find?_some (p := fun x : VertexMove (G := G) CA CB =>
      decide (x.vertex = v ∧ HammingWeight (z + x.effect L R) < HammingWeight z)) h
    simpa only [parallelMoveAt, hf, Option.getD_some] using of_decide_eq_true hs

/-- Apply the batch selected from the current visible word. -/
def parallelVisibleStep (allowed : List (VertexMove (G := G) CA CB)) (z : Bits (Face A B G)) : Bits (Face A B G) :=
  z + ∑ v ∈ selectParallelGrids L R (improvingVertices L R CA CB z), (parallelMoveAt L R allowed z v).effect L R

def parallelReadoutStep (allowed : List (VertexMove (G := G) CA CB)) (side : Bool)
    (z : Bits (Face A B G)) : Bits (Face A B G) :=
  ∑ v ∈ selectParallelGrids L R (improvingVertices L R CA CB z), (parallelMoveAt L R allowed z v).readout L R side

theorem parallelVisibleStep_batch_drop (allowed : List (VertexMove (G := G) CA CB)) (hwhole : ∀ m, m ∈ allowed)
    (z : Bits (Face A B G)) (hΔ : Fintype.card B = Fintype.card A) :
    HammingWeight (parallelVisibleStep L R allowed z) +
      (selectParallelGrids L R (improvingVertices L R CA CB z)).card ≤ HammingWeight z := by
  let I := improvingVertices L R CA CB z
  let s := selectParallelGrids L R I
  let m := parallelMoveAt L R allowed z
  let patch (v : Vertex G) := (m v).effect L R
  obtain ⟨hsub, hdis, _⟩ := selectParallelGrids_spec L R I hΔ
  have hat (v : Vertex G) (hv : v ∈ s) : (m v).vertex = v ∧ HammingWeight (z + patch v) < HammingWeight z :=
    parallelMoveAt_spec L R allowed hwhole z (hsub hv)
  have hsupp (v : Vertex G) (hv : v ∈ s) : hammingSupport (patch v) ⊆ gridFaces L R v := by
    have h := hammingSupport_extendCorner_subset_grid L R (m v).vertex ((m v).columns.val + (m v).rows.val)
    simpa only [patch, VertexMove.effect, (hat v hv).1] using h
  have hd : (s : Set (Vertex G)).PairwiseDisjoint (fun v => hammingSupport (patch v)) := by
    intro u hu v hv hne
    exact (hdis hu hv hne).mono (hsupp u hu) (hsupp v hv)
  exact disjoint_batch_weight_drop patch s z hd (fun v hv => (hat v hv).2)

theorem parallelVisibleStep_weight_drop (allowed : List (VertexMove (G := G) CA CB)) (hwhole : ∀ m, m ∈ allowed)
    (z : Bits (Face A B G)) (hΔ : Fintype.card B = Fintype.card A) :
    ((improvingVertices L R CA CB z).card : ℝ) ≤ (1 + 3 * (Fintype.card A : ℝ) ^ 2) *
      ((HammingWeight z : ℝ) - HammingWeight (parallelVisibleStep L R allowed z)) := by
  let I := improvingVertices L R CA CB z
  let s := selectParallelGrids L R I
  have hw := parallelVisibleStep_batch_drop L R allowed hwhole z hΔ
  have hcard := (selectParallelGrids_spec L R I hΔ).2.2
  have hw' : (HammingWeight (parallelVisibleStep L R allowed z) : ℝ) + s.card ≤ HammingWeight z := by exact_mod_cast hw
  have hc : (I.card : ℝ) ≤ (1 + 3 * (Fintype.card A : ℝ) ^ 2) * s.card := by exact_mod_cast hcard
  exact hc.trans (mul_le_mul_of_nonneg_left (by linarith only [hw']) (by positivity))

private theorem exists_applyGridMoves (moves : Vertex G → VertexMove (G := G) CA CB) (s : Finset (Vertex G))
    (h : LineWords A B G) (side : Bool) (hc : h.RespectsCodes CA CB) :
    ∃ h' : LineWords A B G, h'.RespectsCodes CA CB ∧
      h'.faceParity L R = h.faceParity L R + ∑ v ∈ s, (moves v).effect L R ∧
      h'.wordOnColor L R side = h.wordOnColor L R side + ∑ v ∈ s, (moves v).readout L R side ∧
      h'.activeEdges.card ≤ h.activeEdges.card + (Fintype.card A + Fintype.card B) * s.card := by
  induction s using Finset.induction_on generalizing h with
  | empty => exact ⟨h, hc, by simp, by simp, by simp⟩
  | @insert v s hv ih =>
    obtain ⟨h', hc', hp, hr, hN⟩ := ih (h.applyMove L R (moves v)) (h.applyMove_respectsCodes L R (moves v) hc)
    refine ⟨h', hc', ?_, ?_, ?_⟩
    · simp only [hp, LineWords.applyMove_faceParity, Finset.sum_insert hv, add_assoc]
    · simp only [hr, LineWords.applyMove_wordOnColor, Finset.sum_insert hv, add_assoc]
    · rw [Finset.card_insert_of_notMem hv, Nat.mul_succ]
      exact hN.trans ((Nat.add_le_add (h.applyMove_activeEdges_card_le L R (moves v)) le_rfl).trans_eq (by ac_rfl))

theorem exists_parallelLineUpdate (allowed : List (VertexMove (G := G) CA CB)) (side : Bool)
    (h : LineWords A B G) (z noise : Bits (Face A B G)) (hc : h.RespectsCodes CA CB)
    (hz : h.faceParity L R + noise = z) :
    ∃ h' : LineWords A B G, h'.RespectsCodes CA CB ∧ h'.faceParity L R + noise = parallelVisibleStep L R allowed z ∧
      h'.wordOnColor L R side = h.wordOnColor L R side + parallelReadoutStep L R allowed side z ∧
      h'.activeEdges.card ≤ h.activeEdges.card + (Fintype.card A + Fintype.card B) *
        (selectParallelGrids L R (improvingVertices L R CA CB z)).card := by
  let s := selectParallelGrids L R (improvingVertices L R CA CB z)
  let moves := parallelMoveAt L R allowed z
  obtain ⟨h', hc', hp, hr, hN⟩ := exists_applyGridMoves L R moves s h side hc
  refine ⟨h', hc', ?_, hr, hN⟩
  rw [hp, add_right_comm, hz] <;> rfl

variable [Nonempty A] [Nonempty B]

theorem parallelVisibleStep_contraction (allowed : List (VertexMove (G := G) CA CB)) (hwhole : ∀ m, m ∈ allowed)
    (h : LineWords A B G) (noise : Bits (Face A B G)) {ρ lam : ℝ}
    (hc : h.RespectsCodes CA CB) (hm : h.LocallyLineMinimal L R CA CB)
    (he : HasProductExpansion CA CB (ρ * Fintype.card A)) (hγ : 0 < spectralMargin (ρ / 2) lam)
    (hΔ : Fintype.card B = Fintype.card A) (hρ : 0 < ρ) (hlam : 0 ≤ lam)
    (hL : WalkNormBound (leftSteps L) lam) (hR : WalkNormBound (rightSteps R) lam)
    (hbudget : (h.activeEdges.card : ℝ) ≤ spectralMargin (ρ / 2) lam * Fintype.card G /
      (2 * quadraticCoefficient (ρ / 2) (Fintype.card A))) :
    let a := ρ / 2
    let Δ : ℝ := Fintype.card A
    let H := 1 + 3 * Δ ^ 2
    let z := h.faceParity L R + noise
    (HammingWeight (parallelVisibleStep L R allowed z) : ℝ) ≤
      (1 - parallelStepFactor a Δ lam H) * HammingWeight z + parallelStepFactor a Δ lam H *
        parallelNoiseFactor a lam * HammingWeight noise := by
  have hcount := h.locallyMinimal_improvement_incidence L R noise hc hm he hΔ hρ hlam hL hR
  have hp : (0 : ℝ) < Fintype.card A := by exact_mod_cast Fintype.card_pos
  have hg : (0 : ℝ) < Fintype.card G := by exact_mod_cast Fintype.card_pos
  exact parallel_mismatch_step (by positivity) hp hg (by positivity) hγ (by positivity) hbudget hcount
    (h.weight_visible_le L R noise hΔ) (parallelVisibleStep_weight_drop L R allowed hwhole _ hΔ)

omit [Nonempty A] [Nonempty B] in
/-- Improvement is decided by the visible bits in the queried grid. -/
theorem mem_improvingVertices_congr (v : Vertex G) (z z' : Bits (Face A B G))
    (h : restrictCorner L R v z = restrictCorner L R v z') :
    v ∈ improvingVertices L R CA CB z ↔ v ∈ improvingVertices L R CA CB z' := by
  simp only [mem_improvingVertices]
  refine exists_congr fun w => and_congr_right fun _ => ?_
  rw [cornerImproves_iff L R v z, cornerImproves_iff L R v z', h]

omit [Nonempty A] [Nonempty B] in
theorem parallelMoveAt_congr (allowed : List (VertexMove (G := G) CA CB))
    (v : Vertex G) (z z' : Bits (Face A B G)) (hz : restrictCorner L R v z = restrictCorner L R v z') :
    parallelMoveAt L R allowed z v = parallelMoveAt L R allowed z' v := by
  have hPred : (fun m : VertexMove (G := G) CA CB =>
        decide (m.vertex = v ∧ HammingWeight (z + m.effect L R) < HammingWeight z)) =
      (fun m : VertexMove (G := G) CA CB =>
        decide (m.vertex = v ∧ HammingWeight (z' + m.effect L R) < HammingWeight z')) := by
    funext m
    have he : (m.vertex = v ∧ HammingWeight (z + m.effect L R) < HammingWeight z) ↔
        (m.vertex = v ∧ HammingWeight (z' + m.effect L R) < HammingWeight z') := by
      refine and_congr_right fun hm => ?_
      rw [VertexMove.effect, hm, cornerImproves_iff L R v z, cornerImproves_iff L R v z', hz]
    simp only [he]
  simp only [parallelMoveAt, firstImprovingMove, hPred]

omit [DecidableEq A] [DecidableEq B] [Nonempty A] [Nonempty B] in
theorem parallelMoveAt_vertex (allowed : List (VertexMove (G := G) CA CB))
    (z : Bits (Face A B G)) (v : Vertex G) : (parallelMoveAt L R allowed z v).vertex = v := by
  cases h : firstImprovingMove L R allowed z v with
  | none => simp [parallelMoveAt, h]
  | some m =>
    have hfind := List.find?_some (p := fun k : VertexMove (G := G) CA CB =>
      decide (k.vertex = v ∧ HammingWeight (z + k.effect L R) < HammingWeight z)) h
    simpa only [parallelMoveAt, h, Option.getD_some] using (of_decide_eq_true hfind).1

end

end QLDPCEncoding.Tanner
