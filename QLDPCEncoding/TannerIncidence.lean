import QLDPCEncoding.TannerEdges
import QLDPCEncoding.WalkMixing

/-!
# Incidence counting on the native Tanner complex

The counts use the incident faces and their labelled parallel and
opposite sides. The two walk estimates of Appendix A follow by
reindexing those counts in the left and right walks.
-/

namespace QLDPCEncoding.Tanner

noncomputable section

open scoped BigOperators

def activeIndicator {E : Type*} [DecidableEq E] (s : Finset E) (e : E) : ℝ := if e ∈ s then 1 else 0

theorem activeIndicator_binary {E : Type*} [DecidableEq E] (s : Finset E) (e : E) :
    activeIndicator s e = 0 ∨ activeIndicator s e = 1 := by
  by_cases h : e ∈ s <;> simp [activeIndicator, h]

theorem activeIndicator_nonneg {E : Type*} [DecidableEq E] (s : Finset E) (e : E) :
    0 ≤ activeIndicator s e := by
  rcases activeIndicator_binary s e with h | h <;> simp [h]

theorem activeIndicator_le_one {E : Type*} [DecidableEq E] (s : Finset E) (e : E) :
    activeIndicator s e ≤ 1 := by
  rcases activeIndicator_binary s e with h | h <;> simp [h]

theorem sum_active_mul {E : Type*} [Fintype E] [DecidableEq E] (s : Finset E) (f : E → ℝ) :
    (∑ e : ↥s, f e.val) = ∑ e, activeIndicator s e * f e := by
  calc
    _ = ∑ e ∈ s, f e := (Finset.sum_subtype s (fun _ => Iff.rfl) f).symm
    _ = ∑ e ∈ Finset.univ.filter (· ∈ s), f e := by simp
    _ = _ := by rw [Finset.sum_filter]; simp only [activeIndicator, ite_mul, one_mul, zero_mul]

theorem sum_activeIndicator {E : Type*} [Fintype E] [DecidableEq E] (s : Finset E) :
    ∑ e, activeIndicator s e = s.card := by
  simpa [nsmul_eq_mul] using (sum_active_mul s (fun _ => (1 : ℝ))).symm

variable {A B G : Type*} [Group G] [Fintype A] [Fintype B] [Fintype G]
  [DecidableEq A] [DecidableEq B] [DecidableEq G]

variable (L : PairedLabels A G) (R : PairedLabels B G) (s : Finset (Edge A B G))

def leftActive (j : Bool) (a : A) (x : G) : ℝ := activeIndicator s (.inl (j, a, x))

def rightActive (i : Bool) (b : B) (x : G) : ℝ := activeIndicator s (.inr (i, b, x))

def leftCount (v : Vertex G) : ℝ := ∑ a, activeIndicator s (.inl (leftAt L v a))

def rightCount (v : Vertex G) : ℝ := ∑ b, activeIndicator s (.inr (rightAt R v b))

def activeDegree (v : Vertex G) : ℝ := leftCount L s v + rightCount R s v

theorem leftCount_bounds (v : Vertex G) : 0 ≤ leftCount L s v ∧ leftCount L s v ≤ Fintype.card A := by
  refine ⟨Finset.sum_nonneg (fun _ _ => activeIndicator_nonneg _ _), ?_⟩
  calc
    _ ≤ ∑ _ : A, (1 : ℝ) := Finset.sum_le_sum fun _ _ => activeIndicator_le_one _ _
    _ = _ := by simp

theorem rightCount_bounds (v : Vertex G) : 0 ≤ rightCount R s v ∧ rightCount R s v ≤ Fintype.card B := by
  refine ⟨Finset.sum_nonneg (fun _ _ => activeIndicator_nonneg _ _), ?_⟩
  calc
    _ ≤ ∑ _ : B, (1 : ℝ) := Finset.sum_le_sum fun _ _ => activeIndicator_le_one _ _
    _ = _ := by simp

theorem activeDegree_nonneg (v : Vertex G) : 0 ≤ activeDegree L R s v :=
  add_nonneg (leftCount_bounds L s v).1 (rightCount_bounds R s v).1

/-- The active parallel partners across all the faces of the edge. -/
def parallelCount : Edge A B G → ℝ :=
  Sum.elim
    (fun e => ∑ b, activeIndicator s (.inl (leftFaceEdge R
      (faceAt L R (leftEnd L false e) e.2.1 b) (!e.1))))
    (fun e => ∑ a, activeIndicator s (.inr (rightFaceEdge L
      (faceAt L R (rightEnd R false e) a e.2.1) (!e.1))))

/-- The active opposite sides on the local faces, with multiplicity. -/
def oppositeCount (v : Vertex G) : ℝ := ∑ a, ∑ b,
  (activeIndicator s (.inl (leftFaceEdge R (faceAt L R v a b) (!v.2.1))) +
    activeIndicator s (.inr (rightFaceEdge L (faceAt L R v a b) (!v.1))))

theorem parallelCount_inl (j : Bool) (a : A) (x : G) :
    parallelCount L R s (.inl (j, a, x)) = ∑ b, leftActive s (!j) a (x * R.generator b) := by
  simp only [parallelCount, Sum.elim_inl]
  apply Finset.sum_congr rfl
  intro b _
  exact congrArg (fun e => activeIndicator s (.inl e))
    (leftFaceEdge_faceAt_opposite L R (leftEnd L false (j, a, x)) a b)

theorem parallelCount_inr (i : Bool) (b : B) (x : G) :
    parallelCount L R s (.inr (i, b, x)) = ∑ a, rightActive s (!i) b (L.generator a * x) := by
  simp only [parallelCount, Sum.elim_inr]
  apply Finset.sum_congr rfl
  intro a _
  exact congrArg (fun e => activeIndicator s (.inr e))
    (rightFaceEdge_faceAt_opposite L R (rightEnd R false (i, b, x)) a b)

theorem oppositeCount_eq (v : Vertex G) :
    oppositeCount L R s v = (∑ b, leftCount L s (rightNeighbor R v b)) +
      ∑ a, rightCount R s (leftNeighbor L v a) := by
  simp only [oppositeCount, leftFaceEdge_faceAt_opposite, rightFaceEdge_faceAt_opposite,
    Finset.sum_add_distrib, leftCount, rightCount]
  congr 1
  exact Finset.sum_comm

def incidence (e : Edge A B G) (v : Vertex G) : ℝ :=
  ∑ i : Bool, if edgeEnd L R i e = v then 1 else 0

theorem sum_incident_values (e : Edge A B G) (t : Vertex G → ℝ) :
    (∑ v, incidence L R e v * t v) = ∑ i : Bool, t (edgeEnd L R i e) := by
  simp only [incidence, Finset.sum_mul, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_comm]
  simp

private theorem sum_incidence_via_slots {V E K : Type*} [Fintype V] [Fintype E] [Fintype K] [DecidableEq V]
    (chart : V × K ≃ Bool × E) (endpoint : Bool → E → V)
    (h : ∀ v a, endpoint (chart (v, a)).1 (chart (v, a)).2 = v) (f : E → ℝ) (v : V) :
    (∑ e, f e * (∑ i : Bool, if endpoint i e = v then 1 else 0)) = ∑ a, f (chart (v, a)).2 := by
  calc
    _ = ∑ p : Bool × E, f p.2 * (if endpoint p.1 p.2 = v then 1 else 0) := by
      simp only [Fintype.sum_prod_type, Finset.mul_sum]
      exact Finset.sum_comm
    _ = ∑ p : V × K, f (chart p).2 * (if endpoint (chart p).1 (chart p).2 = v then 1 else 0) :=
      (Equiv.sum_comp chart (fun p => f p.2 * (if endpoint p.1 p.2 = v then 1 else 0))).symm
    _ = _ := by
      simp only [Fintype.sum_prod_type, h, mul_ite, mul_one, mul_zero]
      rw [Finset.sum_comm]
      simp

theorem sum_active_incidence (v : Vertex G) :
    ∑ e : ↥s, incidence L R e.val v = activeDegree L R s v := by
  rw [sum_active_mul s (fun e => incidence L R e v), Fintype.sum_sum_type]
  exact congrArg₂ (· + ·)
    (sum_incidence_via_slots (leftVertexSlots L) (leftEnd L) (leftEnd_leftAt L)
      (fun e => activeIndicator s (.inl e)) v)
    (sum_incidence_via_slots (rightVertexSlots R) (rightEnd R) (rightEnd_rightAt R)
      (fun e => activeIndicator s (.inr e)) v)

theorem sum_activeDegree : ∑ v, activeDegree L R s v = 2 * (s.card : ℝ) := by
  simp_rw [← sum_active_incidence L R s]
  rw [Finset.sum_comm]
  have h (e : Edge A B G) : ∑ v, incidence L R e v = 2 := by
    simpa using sum_incident_values L R e (fun _ => (1 : ℝ))
  simp only [h, Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]
  ring

/-- Either checkerboard side contains one endpoint of each active edge. -/
theorem sum_activeDegree_color (side : Bool) :
    (∑ v, if vertexColor v = side then activeDegree L R s v else 0) = (s.card : ℝ) := by
  let selected (v : Vertex G) : ℝ := if vertexColor v = side then 1 else 0
  have hper (e : Edge A B G) : (∑ v, incidence L R e v * selected v) = 1 := by
    rw [sum_incident_values, Fintype.sum_bool]
    dsimp only [selected]
    rw [edgeEnd_vertexColor]
    cases vertexColor (edgeEnd L R false e) <;> cases side <;> norm_num
  calc
    _ = ∑ v, activeDegree L R s v * selected v := by
      apply Finset.sum_congr rfl
      intro v _
      by_cases h : vertexColor v = side <;> simp [selected, h]
    _ = ∑ e : ↥s, ∑ v, incidence L R e.val v * selected v := by
      simp only [← sum_active_incidence L R s, Finset.sum_mul]
      exact Finset.sum_comm
    _ = _ := by simp [hper]

private theorem sum_direction_masses :
    (∑ j, ∑ a, ∑ x, leftActive s j a x) + (∑ i, ∑ b, ∑ x, rightActive s i b x) = s.card := by
  simpa only [Fintype.sum_sum_type, Fintype.sum_prod_type, leftActive, rightActive] using sum_activeIndicator s

private theorem sum_leftCount_class (i j : Bool) :
    ∑ x : G, leftCount L s (i, j, x) = ∑ a, ∑ x, leftActive s j a x := by
  let f (p : A × G) := activeIndicator s (.inl (j, p))
  change (∑ x : G, ∑ a : A, f (L.leftOrientation i (a, x))) = ∑ a, ∑ x, f (a, x)
  rw [Finset.sum_comm]
  simpa only [Fintype.sum_prod_type] using Equiv.sum_comp (L.leftOrientation i) f

private theorem sum_rightCount_class (i j : Bool) :
    ∑ x : G, rightCount R s (i, j, x) = ∑ b, ∑ x, rightActive s i b x := by
  let f (p : B × G) := activeIndicator s (.inr (i, p))
  change (∑ x : G, ∑ b : B, f (R.rightOrientation j (b, x))) = ∑ b, ∑ x, f (b, x)
  rw [Finset.sum_comm]
  simpa only [Fintype.sum_prod_type] using Equiv.sum_comp (R.rightOrientation j) f

def leftSteps : A → Equiv.Perm G := fun a => Equiv.mulLeft (L.generator a)

def rightSteps : B → Equiv.Perm G := fun b => Equiv.mulRight (R.generator b)

variable [Nonempty A] [Nonempty B]

/-- The first inequality of the walk estimates in Appendix A, for the
literal labelled edges. -/
theorem parallel_mixing_bound (hΔ : Fintype.card B = Fintype.card A) {lam : ℝ} (hlam : 0 ≤ lam)
    (hL : WalkNormBound (leftSteps L) lam) (hR : WalkNormBound (rightSteps R) lam) :
    ∑ e : ↥s, parallelCount L R s e.val ≤
      Fintype.card A * ((s.card : ℝ) / Fintype.card G + lam) * s.card := by
  have hl₀ : 0 ≤ ∑ j, ∑ a, ∑ x, leftActive s j a x := by
    exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
      activeIndicator_nonneg _ _
  have hr₀ : 0 ≤ ∑ i, ∑ b, ∑ x, rightActive s i b x := by
    exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
      activeIndicator_nonneg _ _
  have hl : ∑ j, ∑ a, ∑ x, leftActive s j a x ≤ (s.card : ℝ) := by
    rw [← sum_direction_masses s]
    exact le_add_of_nonneg_right hr₀
  have hr : ∑ i, ∑ b, ∑ x, rightActive s i b x ≤ (s.card : ℝ) := by
    rw [← sum_direction_masses s]
    exact le_add_of_nonneg_left hl₀
  have hleft := parallel_walk_bound (rightSteps R) hlam hR (leftActive s)
    (fun _ _ _ => activeIndicator_binary _ _) hl
  have hright := parallel_walk_bound (leftSteps L) hlam hL (rightActive s)
    (fun _ _ _ => activeIndicator_binary _ _) hr
  rw [hΔ] at hleft
  rw [sum_active_mul, Fintype.sum_sum_type]
  simp only [Fintype.sum_prod_type, parallelCount_inl, parallelCount_inr]
  exact (add_le_add hleft hright).trans_eq (by rw [← mul_add, sum_direction_masses s])

private theorem sum_source_classes_le (i j : Bool) :
    (∑ x : G, leftCount L s (i, !j, x)) + (∑ x : G, rightCount R s (!i, j, x)) ≤ s.card := by
  rw [sum_leftCount_class, sum_rightCount_class, ← sum_direction_masses s]
  exact add_le_add
    (Finset.single_le_sum (f := fun k : Bool => ∑ a, ∑ x, leftActive s k a x)
      (fun k _ => Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun x _ =>
        activeIndicator_nonneg s (.inl (k, a, x))) (Finset.mem_univ (!j)))
    (Finset.single_le_sum (f := fun k : Bool => ∑ b, ∑ x, rightActive s k b x)
      (fun k _ => Finset.sum_nonneg fun b _ => Finset.sum_nonneg fun x _ =>
        activeIndicator_nonneg s (.inr (k, b, x))) (Finset.mem_univ (!i)))

/-- The second inequality of the walk estimates in Appendix A, for the
literal opposite sides of faces. -/
theorem opposite_mixing_bound (hΔ : Fintype.card B = Fintype.card A) {lam : ℝ} (hlam : 0 ≤ lam)
    (hL : WalkNormBound (leftSteps L) lam) (hR : WalkNormBound (rightSteps R) lam) :
    (∑ v, activeDegree L R s v * oppositeCount L R s v) ≤
      2 * Fintype.card A * (s.card : ℝ) ^ 2 / Fintype.card G + 4 * lam * (Fintype.card A : ℝ) ^ 2 * s.card := by
  let c (k : Bool × Bool) (x : G) := leftCount L s (k.1, k.2, x)
  let r (k : Bool × Bool) (x : G) := rightCount R s (k.1, k.2, x)
  let p := (Equiv.refl Bool).prodCongr Equiv.boolNot
  let q := Equiv.boolNot.prodCongr (Equiv.refl Bool)
  let Δ : ℝ := Fintype.card A
  have hΔ₀ : Δ ≠ 0 := by
    change (Fintype.card A : ℝ) ≠ 0
    exact_mod_cast (Fintype.card_ne_zero : Fintype.card A ≠ 0)
  have hv (f : Vertex G → ℝ) : ∑ v, f v = ∑ k : Bool × Bool, ∑ x : G, f (k.1, k.2, x) := by
    simp only [Fintype.sum_prod_type]
  have htotal : ∑ k, ∑ x, (c k x + r k x) = 2 * (s.card : ℝ) := by
    have h := sum_activeDegree L R s
    rw [hv] at h
    exact h
  have hc (k : Bool × Bool) (x : G) : 0 ≤ c k x ∧ c k x ≤ Δ := leftCount_bounds L s _
  have hr (k : Bool × Bool) (x : G) : 0 ≤ r k x ∧ r k x ≤ Δ := by
    simpa only [r, Δ, hΔ] using rightCount_bounds R s (k.1, k.2, x)
  have hsource (k : Bool × Bool) : (∑ x, c (p k) x) + (∑ x, r (q k) x) ≤ (s.card : ℝ) :=
    sum_source_classes_le L R s k.1 k.2
  have hmix := weighted_opposite_walk_bound (rightSteps R) (leftSteps L) p q c r (D := Δ) (N := s.card) hlam
    (by dsimp [Δ]; positivity) (by positivity) hR hL hc hr htotal hsource
  have hop (k : Bool × Bool) (x : G) : oppositeCount L R s (k.1, k.2, x) =
      Δ * (walkAverage (rightSteps R) (c (p k)) x + walkAverage (leftSteps L) (r (q k)) x) := by
    rw [oppositeCount_eq]
    change (∑ b, c (p k) (rightSteps R b x)) + (∑ a, r (q k) (leftSteps L a x)) = _
    simp only [walkAverage, hΔ]
    change _ = Δ * ((∑ b, c (p k) (rightSteps R b x)) / Δ + (∑ a, r (q k) (leftSteps L a x)) / Δ)
    field_simp
  calc
    _ = Δ * ∑ k, ∑ x, (c k x + r k x) *
        (walkAverage (rightSteps R) (c (p k)) x + walkAverage (leftSteps L) (r (q k)) x) := by
      rw [hv]
      simp only [hop, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k _
      apply Finset.sum_congr rfl
      intro x _
      change (c k x + r k x) * _ = _
      ring
    _ ≤ Δ * (2 * (s.card : ℝ) ^ 2 / Fintype.card G + 4 * lam * Δ * s.card) :=
      mul_le_mul_of_nonneg_left hmix (by dsimp [Δ]; positivity)
    _ = _ := by dsimp [Δ]; ring

/-- The charged incidence lemma on the manuscript's physically labelled
faces. The local allowances enter only through the edge and vertex inequalities. -/
theorem incidence_on_faces (hΔ : Fintype.card B = Fintype.card A) {x lam : ℝ} (hx : 0 < x) (hlam : 0 ≤ lam)
    (hL : WalkNormBound (leftSteps L) lam) (hR : WalkNormBound (rightSteps R) lam)
    (u : ↥s → ℝ) (w : Vertex G → ℝ)
    (he : ∀ e : ↥s, x * Fintype.card A ≤ parallelCount L R s e.val +
      (∑ i : Bool, activeDegree L R s (edgeEnd L R i e.val)) + u e)
    (hv : ∀ v, x * Fintype.card A * activeDegree L R s v ≤ oppositeCount L R s v + w v) :
    spectralMargin x lam * s.card ≤
      quadraticCoefficient x (Fintype.card A) * (s.card : ℝ) ^ 2 / Fintype.card G +
        (x / Fintype.card A) * (∑ e, u e) + (∑ v, activeDegree L R s v * w v) / (Fintype.card A : ℝ) ^ 2 := by
  have hdeg : 0 < (Fintype.card A : ℝ) := by exact_mod_cast (Fintype.card_pos : 0 < Fintype.card A)
  have hg : 0 < (Fintype.card G : ℝ) := by exact_mod_cast (Fintype.card_pos : 0 < Fintype.card G)
  have hEdge (e : ↥s) : x * Fintype.card A ≤ parallelCount L R s e.val +
      (∑ v, incidence L R e.val v * activeDegree L R s v) + u e := by
    rw [sum_incident_values]
    exact he e
  rw [← Fintype.card_coe s]
  refine incidence_estimate (fun e v => incidence L R e.val v)
    (activeDegree L R s) (oppositeCount L R s) w (fun e => parallelCount L R s e.val) u
    hx hdeg hg (sum_active_incidence L R s) (activeDegree_nonneg L R s) hEdge hv ?_ ?_
  · simpa only [Fintype.card_coe] using parallel_mixing_bound L R s hΔ hlam hL hR
  · simpa only [Fintype.card_coe] using opposite_mixing_bound L R s hΔ hlam hL hR

end

end QLDPCEncoding.Tanner
