import QLDPCEncoding.TannerProductExpansion

/-!
# Initial line assignments from local tensor decompositions

Each edge reads its constituent word at the unique endpoint of the chosen
checkerboard color. When both vertex classes of that color are restrictions
of the same physical word, the resulting assignment has even face parity.
-/

namespace QLDPCEncoding.Tanner

open QEC.Coding QEC.Coding.QuantumTanner
open scoped BigOperators

noncomputable section

/-- The vertices at which at least one check bit is nonzero. -/
def nonzeroCheckVertices {I V : Type*} [Fintype I] [DecidableEq V]
    (checksAt : I → V) (syndrome : Bits I) : Finset V :=
  (hammingSupport syndrome).image checksAt

theorem mem_nonzeroCheckVertices {I V : Type*} [Fintype I] [DecidableEq V]
    (checksAt : I → V) (syndrome : Bits I) (v : V) :
    v ∈ nonzeroCheckVertices checksAt syndrome ↔ ∃ k, checksAt k = v ∧ syndrome k ≠ 0 := by
  simp only [nonzeroCheckVertices, hammingSupport, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  exact exists_congr fun _ => and_comm

theorem card_nonzeroCheckVertices_le {I V : Type*} [Fintype I] [DecidableEq V]
    (checksAt : I → V) (syndrome : Bits I) : (nonzeroCheckVertices checksAt syndrome).card ≤ HammingWeight syndrome :=
  Finset.card_image_le

variable {A B G : Type} [Group G] (L : PairedLabels A G) (R : PairedLabels B G)

def leftLabel (i : Bool) (a : A) : A := if i then L.inverse a else a

def rightLabel (j : Bool) (b : B) : B := if j then R.inverse b else b

theorem leftAt_leftEnd (i : Bool) (e : LeftEdge A G) :
    leftAt L (leftEnd L i e) (leftLabel L i e.2.1) = e := by
  rcases e with ⟨j, a, x⟩
  cases i <;> simp [leftAt, leftEnd, leftLabel, L.involutive a, L.generator_inverse, ← mul_assoc]

theorem rightAt_rightEnd (j : Bool) (e : RightEdge B G) :
    rightAt R (rightEnd R j e) (rightLabel R j e.2.1) = e := by
  rcases e with ⟨i, b, x⟩
  cases j <;> simp [rightAt, rightEnd, rightLabel, R.involutive b, R.generator_inverse, mul_assoc]

theorem leftLabel_leftAt (v : Vertex G) (a : A) : leftLabel L v.1 (leftAt L v a).2.1 = a := by
  rcases v with ⟨i, j, g⟩
  cases i <;> simp [leftLabel, leftAt, L.involutive a]

theorem rightLabel_rightAt (v : Vertex G) (b : B) : rightLabel R v.2.1 (rightAt R v b).2.1 = b := by
  rcases v with ⟨i, j, g⟩
  cases j <;> simp [rightLabel, rightAt, R.involutive b]

theorem faceAt_faceVertex (i j : Bool) (p : Face A B G) :
    faceAt L R (faceVertex L R i j p) (L.corner R i j p).1 (L.corner R i j p).2.1 = p :=
  L.corner_involutive R i j p

def restrictCorner (v : Vertex G) (w : Bits (Face A B G)) : Bits (A × B) :=
  fun p => w (faceAt L R v p.1 p.2)

private def facesOfClass (i j : Bool) : G × (A × B) ≃ Face A B G :=
  ((Equiv.prodComm _ _).trans (Equiv.prodAssoc A B G)).trans (L.corner_involutive R i j).toPerm

variable [Fintype A] [Fintype B] [Fintype G] [DecidableEq A] [DecidableEq B] [DecidableEq G]

theorem sum_cornerWeight_class (i j : Bool) (w : Bits (Face A B G)) :
    (∑ g : G, (HammingWeight (restrictCorner L R (i, j, g) w) : ℝ)) = HammingWeight w := by
  simp only [LineWords.weight_eq_sum, restrictCorner]
  have he (g : G) (a : A) (b : B) : facesOfClass L R i j (g, a, b) = faceAt L R (i, j, g) a b := rfl
  simpa only [Fintype.sum_prod_type, he] using
    Equiv.sum_comp (facesOfClass L R i j) (fun p => LineWords.bitIndicator (w p))

theorem sum_cornerWeight_color_byClass (side : Bool) (w : Bool → Bits (Face A B G)) :
    (∑ v, if vertexColor v = side then (HammingWeight (restrictCorner L R v (w v.2.1)) : ℝ) else 0) =
      (HammingWeight (w false) : ℝ) + HammingWeight (w true) := by
  simp only [Fintype.sum_prod_type, Fintype.sum_bool]
  have h₀ (g : G) : vertexColor (false, false, g) = false := rfl
  have h₁ (g : G) : vertexColor (false, true, g) = true := rfl
  have h₂ (g : G) : vertexColor (true, false, g) = true := rfl
  have h₃ (g : G) : vertexColor (true, true, g) = false := rfl
  cases side <;> simp only [h₀, h₁, h₂, h₃, Bool.true_eq_false, Bool.false_eq_true, eq_self,
    if_true, if_false, Finset.sum_const_zero, add_zero, zero_add, sum_cornerWeight_class] <;> ring

theorem sum_cornerWeight_color (side : Bool) (w : Bits (Face A B G)) :
    (∑ v, if vertexColor v = side then (HammingWeight (restrictCorner L R v w) : ℝ) else 0) =
      2 * (HammingWeight w : ℝ) := by
  simpa only [two_mul] using sum_cornerWeight_color_byClass L R side (fun _ => w)

namespace LineWords

/-- At either selected check color, read the first of its two corner sums. -/
def wordOnColor (h : LineWords A B G) (side : Bool) : Bits (Face A B G) :=
  fun p => h.leftValue R p false + h.rightValue L p side

include L in
private theorem leftValue_weight (h : LineWords A B G) (j : Bool) :
    (HammingWeight (fun p => h.leftValue R p j) : ℝ) =
      ∑ e : A × G, (HammingWeight (h.left (j, e)) : ℝ) := by
  have he (g : G) (a : A) (b : B) :
      h.leftValue R (facesOfClass L R false j (g, a, b)) j = h.left (j, a, g) b :=
    h.leftValue_faceAt L R (false, j, g) a b
  calc
    _ = ∑ p : G × (A × B), bitIndicator (h.leftValue R (facesOfClass L R false j p) j) := by
      rw [weight_eq_sum]
      exact (Equiv.sum_comp (facesOfClass L R false j) (fun p => bitIndicator (h.leftValue R p j))).symm
    _ = ∑ g : G, ∑ a : A, ∑ b : B, bitIndicator (h.left (j, a, g) b) := by
      simp only [Fintype.sum_prod_type, he]
    _ = _ := by
      simp only [Fintype.sum_prod_type, weight_eq_sum]
      exact Finset.sum_comm

include R in
private theorem rightValue_weight (h : LineWords A B G) (i : Bool) :
    (HammingWeight (fun p => h.rightValue L p i) : ℝ) =
      ∑ e : B × G, (HammingWeight (h.right (i, e)) : ℝ) := by
  have he (g : G) (a : A) (b : B) :
      h.rightValue L (facesOfClass L R i false (g, a, b)) i = h.right (i, b, g) a :=
    h.rightValue_faceAt L R (i, false, g) a b
  calc
    _ = ∑ p : G × (A × B), bitIndicator (h.rightValue L (facesOfClass L R i false p) i) := by
      rw [weight_eq_sum]
      exact (Equiv.sum_comp (facesOfClass L R i false) (fun p => bitIndicator (h.rightValue L p i))).symm
    _ = ∑ g : G, ∑ a : A, ∑ b : B, bitIndicator (h.right (i, b, g) a) := by
      simp only [Fintype.sum_prod_type, he]
    _ = ∑ g : G, ∑ b : B, ∑ a : A, bitIndicator (h.right (i, b, g) a) :=
      Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = _ := by
      simp only [Fintype.sum_prod_type, weight_eq_sum]
      exact Finset.sum_comm

private theorem sum_edgeWeight_le (h : LineWords A B G) (hΔ : Fintype.card B = Fintype.card A) :
    (∑ e : Edge A B G, (h.edgeWeight e : ℝ)) ≤ (Fintype.card A : ℝ) * h.activeEdges.card := by
  have he (e : Edge A B G) : (h.edgeWeight e : ℝ) ≤ Fintype.card A * activeIndicator h.activeEdges e := by
    by_cases ha : e ∈ h.activeEdges
    · rw [activeIndicator, if_pos ha, mul_one]
      rcases e with e | e
      · rw [← hΔ]
        exact_mod_cast Finset.card_le_univ (hammingSupport (h.left e))
      · exact_mod_cast Finset.card_le_univ (hammingSupport (h.right e))
    · have hn : ¬ h.IsActive e := fun hn => ha ((h.mem_activeEdges e).mpr hn)
      rcases e with e | e
      · have hz : h.left e = 0 := not_not.mp hn
        simp [edgeWeight, hz, activeIndicator, ha]
      · have hz : h.right e = 0 := not_not.mp hn
        simp [edgeWeight, hz, activeIndicator, ha]
  calc
    _ ≤ ∑ e, (Fintype.card A : ℝ) * activeIndicator h.activeEdges e := Finset.sum_le_sum fun e _ => he e
    _ = _ := by rw [← Finset.mul_sum, sum_activeIndicator]

/-- A class readout uses at most one copy of the mass on its incident edges. -/
theorem weight_wordOnColor_le (h : LineWords A B G) (side : Bool) (hΔ : Fintype.card B = Fintype.card A) :
    (HammingWeight (h.wordOnColor L R side) : ℝ) ≤ (Fintype.card A : ℝ) * h.activeEdges.card := by
  let l (j : Bool) : ℝ := ∑ e : A × G, (HammingWeight (h.left (j, e)) : ℝ)
  let r (i : Bool) : ℝ := ∑ e : B × G, (HammingWeight (h.right (i, e)) : ℝ)
  have hl : l false ≤ ∑ j, l j := Finset.single_le_sum (fun _ _ => by dsimp [l]; positivity) (Finset.mem_univ _)
  have hr : r side ≤ ∑ i, r i := Finset.single_le_sum (fun _ _ => by dsimp [r]; positivity) (Finset.mem_univ _)
  calc
    _ ≤ (HammingWeight (fun p => h.leftValue R p false) : ℝ) + HammingWeight (fun p => h.rightValue L p side) := by
      exact_mod_cast HammingWeight_add_le (fun p => h.leftValue R p false) (fun p => h.rightValue L p side)
    _ = l false + r side := by rw [leftValue_weight L R, rightValue_weight L R]
    _ ≤ (∑ j, l j) + ∑ i, r i := add_le_add hl hr
    _ = ∑ e : Edge A B G, (h.edgeWeight e : ℝ) := by
      simp only [Fintype.sum_sum_type, Fintype.sum_prod_type, edgeWeight, Sum.elim_inl, Sum.elim_inr, l, r]
    _ ≤ _ := sum_edgeWeight_le h hΔ

theorem weight_faceParity_le (h : LineWords A B G) (hΔ : Fintype.card B = Fintype.card A) :
    (HammingWeight (h.faceParity L R) : ℝ) ≤ (Fintype.card A : ℝ) * h.activeEdges.card := by
  let l (j : Bool) : Bits (Face A B G) := fun p => h.leftValue R p j
  let r (i : Bool) : Bits (Face A B G) := fun p => h.rightValue L p i
  have hadd (x y : Bits (Face A B G)) : (HammingWeight (x + y) : ℝ) ≤ (HammingWeight x : ℝ) + HammingWeight y := by
    exact_mod_cast HammingWeight_add_le x y
  change (HammingWeight (l false + l true + r false + r true) : ℝ) ≤ _
  calc
    _ ≤ (HammingWeight (l false) : ℝ) + HammingWeight (l true) + HammingWeight (r false) + HammingWeight (r true) :=
      (hadd _ _).trans (add_le_add ((hadd _ _).trans (add_le_add (hadd _ _) le_rfl)) le_rfl)
    _ = ∑ e : Edge A B G, (h.edgeWeight e : ℝ) := by
      simp only [l, r, leftValue_weight L R, rightValue_weight L R, Fintype.sum_sum_type,
        Fintype.sum_prod_type, Fintype.sum_bool, edgeWeight, Sum.elim_inl, Sum.elim_inr]
      ring
    _ ≤ _ := sum_edgeWeight_le h hΔ

theorem weight_visible_le (h : LineWords A B G) (noise : Bits (Face A B G))
    (hΔ : Fintype.card B = Fintype.card A) :
    (HammingWeight (h.faceParity L R + noise) : ℝ) ≤
      (Fintype.card A : ℝ) * h.activeEdges.card + HammingWeight noise := by
  have hsum : (HammingWeight (h.faceParity L R + noise) : ℝ) ≤
      (HammingWeight (h.faceParity L R) : ℝ) + HammingWeight noise := by
    exact_mod_cast HammingWeight_add_le (h.faceParity L R) noise
  exact hsum.trans (add_le_add (h.weight_faceParity_le L R hΔ) le_rfl)

theorem cornerWord_faceVertex (h : LineWords A B G) (i j : Bool) (p : Face A B G) :
    h.cornerWord L R (faceVertex L R i j p) ((L.corner R i j p).1, (L.corner R i j p).2.1) =
      h.leftValue R p j + h.rightValue L p i := by
  let v := faceVertex L R i j p
  let q := L.corner R i j p
  have hp : faceAt L R v q.1 q.2.1 = p := faceAt_faceVertex L R i j p
  have hL := h.leftValue_faceAt L R v q.1 q.2.1
  have hR := h.rightValue_faceAt L R v q.1 q.2.1
  rw [hp] at hL hR
  exact congrArg₂ (· + ·) hL.symm hR.symm

/-- Assemble the incident words by reading each edge once, from the
endpoint in the specified color. -/
def fromPatches (side : Bool) (columns rows : Vertex G → Bits (A × B)) : LineWords A B G where
  left e :=
    let i := side ^^ e.1
    rowRestriction (leftLabel L i e.2.1) (rows (leftEnd L i e))
  right e :=
    let j := side ^^ e.1
    columnRestriction (rightLabel R j e.2.1) (columns (rightEnd R j e))

theorem fromPatches_leftAt (side : Bool) (columns rows : Vertex G → Bits (A × B))
    (v : Vertex G) (hv : vertexColor v = side) (a : A) :
    (fromPatches L R side columns rows).left (leftAt L v a) = rowRestriction a (rows v) := by
  have hi : (side ^^ v.2.1) = v.1 := by
    rw [← hv]
    rcases v with ⟨i, j, g⟩
    cases i <;> cases j <;> rfl
  change rowRestriction (leftLabel L (side ^^ v.2.1) (leftAt L v a).2.1)
    (rows (leftEnd L (side ^^ v.2.1) (leftAt L v a))) = _
  rw [hi, leftLabel_leftAt, leftEnd_leftAt]

theorem fromPatches_rightAt (side : Bool) (columns rows : Vertex G → Bits (A × B))
    (v : Vertex G) (hv : vertexColor v = side) (b : B) :
    (fromPatches L R side columns rows).right (rightAt R v b) = columnRestriction b (columns v) := by
  have hj : (side ^^ v.1) = v.2.1 := by
    rw [← hv]
    rcases v with ⟨i, j, g⟩
    cases i <;> cases j <;> rfl
  change columnRestriction (rightLabel R (side ^^ v.1) (rightAt R v b).2.1)
    (columns (rightEnd R (side ^^ v.1) (rightAt R v b))) = _
  rw [hj, rightLabel_rightAt, rightEnd_rightAt]

theorem fromPatches_respectsCodes (side : Bool) (columns rows : Vertex G → Bits (A × B))
    {CA : LinearCode Bit A} {CB : LinearCode Bit B} (hc : ∀ v, columns v ∈ (columnCode CA).carrier)
    (hr : ∀ v, rows v ∈ (rowCode CB).carrier) : (fromPatches L R side columns rows).RespectsCodes CA CB := by
  constructor
  · intro e
    exact hr (leftEnd L (side ^^ e.1) e) (leftLabel L (side ^^ e.1) e.2.1)
  · intro e
    exact hc (rightEnd R (side ^^ e.1) e) (rightLabel R (side ^^ e.1) e.2.1)

theorem fromPatches_cornerWord (side : Bool) (columns rows : Vertex G → Bits (A × B))
    (v : Vertex G) (hv : vertexColor v = side) :
    (fromPatches L R side columns rows).cornerWord L R v = columns v + rows v := by
  funext ⟨a, b⟩
  change (fromPatches L R side columns rows).left (leftAt L v a) b +
    (fromPatches L R side columns rows).right (rightAt R v b) a = _
  rw [fromPatches_leftAt L R side columns rows v hv, fromPatches_rightAt L R side columns rows v hv]
  exact add_comm _ _

theorem degree_eq_activeRows_add_columns (h : LineWords A B G) (v : Vertex G) (columns rows : Bits (A × B))
    (hr : ∀ a, h.left (leftAt L v a) = rowRestriction a rows)
    (hc : ∀ b, h.right (rightAt R v b) = columnRestriction b columns) :
    activeDegree L R h.activeEdges v = (activeColumns columns : ℝ) + activeRows rows := by
  classical
  have hleft : leftCount L h.activeEdges v = activeRows rows := by
    change (∑ a, activeIndicator h.activeEdges (.inl (leftAt L v a))) = _
    simp only [activeIndicator, mem_activeEdges, IsActive, Sum.elim_inl, hr]
    rw [← Finset.sum_filter]
    simp [activeRows]
  have hright : rightCount R h.activeEdges v = activeColumns columns := by
    change (∑ b, activeIndicator h.activeEdges (.inr (rightAt R v b))) = _
    simp only [activeIndicator, mem_activeEdges, IsActive, Sum.elim_inr, hc]
    rw [← Finset.sum_filter]
    simp [activeColumns]
  rw [activeDegree, hleft, hright, add_comm]

theorem wordOnColor_and_parity_of_classCorners (h : LineWords A B G) (side : Bool)
    (w : Bool → Bits (Face A B G))
    (hw : ∀ v, vertexColor v = side → h.cornerWord L R v = restrictCorner L R v (w v.2.1)) :
    h.wordOnColor L R side = w false ∧ h.faceParity L R = w false + w true := by
  have hcorner (p : Face A B G) (j : Bool) :
      h.leftValue R p j + h.rightValue L p (side ^^ j) = w j p := by
    let v := faceVertex L R (side ^^ j) j p
    let q := L.corner R (side ^^ j) j p
    have hv : vertexColor v = side := by cases side <;> cases j <;> rfl
    have he := congrFun (hw v hv) (q.1, q.2.1)
    change _ = w j (faceAt L R v q.1 q.2.1) at he
    have hp : faceAt L R v q.1 q.2.1 = p := faceAt_faceVertex L R (side ^^ j) j p
    rw [hp] at he
    exact (h.cornerWord_faceVertex L R (side ^^ j) j p).symm.trans he
  constructor
  · funext p
    simpa [wordOnColor] using hcorner p false
  · funext p
    rw [h.faceParity_split L R p side false]
    have h₀ : h.leftValue R p false + h.rightValue L p side = w false p := by simpa using hcorner p false
    have h₁ : h.leftValue R p true + h.rightValue L p (!side) = w true p := by
      cases side <;> simpa using hcorner p true
    rw [Bool.not_false, h₀, h₁]
    rfl

theorem wordOnColor_and_parity_of_corners (h : LineWords A B G) (side : Bool) (w : Bits (Face A B G))
    (hw : ∀ v, vertexColor v = side → h.cornerWord L R v = restrictCorner L R v w) :
    h.wordOnColor L R side = w ∧ ∀ p, h.faceParity L R p = 0 := by
  obtain ⟨hword, hpar⟩ := wordOnColor_and_parity_of_classCorners L R h side (fun _ => w) hw
  exact ⟨hword, fun p => (congrFun hpar p).trans (bit_add_self (w p))⟩

/-- Two possibly different class words determine an assignment whose face
defect is their sum and whose active edge count is bounded by their mass. -/
theorem exists_initial_of_classWords (side : Bool) (w : Bool → Bits (Face A B G))
    {CA : LinearCode Bit A} {CB : LinearCode Bit B}
    {a : ℝ} (ha : 0 < a) (he : HasProductExpansion CA CB a)
    (hw : ∀ v, vertexColor v = side → restrictCorner L R v (w v.2.1) ∈ (dualTensorCode CA CB).carrier) :
    ∃ h : LineWords A B G, h.RespectsCodes CA CB ∧ h.wordOnColor L R side = w false ∧
      h.faceParity L R = w false + w true ∧
      (h.activeEdges.card : ℝ) ≤ ((HammingWeight (w false) : ℝ) + HammingWeight (w true)) / a := by
  classical
  have hparts (v : {v : Vertex G // vertexColor v = side}) := he _ (hw v.val v.prop)
  choose cols rows hcol hrow hsum hcost using hparts
  let c (v : Vertex G) : Bits (A × B) := if hv : vertexColor v = side then cols ⟨v, hv⟩ else 0
  let r (v : Vertex G) : Bits (A × B) := if hv : vertexColor v = side then rows ⟨v, hv⟩ else 0
  let h := fromPatches L R side c r
  have hc (v : Vertex G) : c v ∈ (columnCode CA).carrier := by
    by_cases hv : vertexColor v = side
    · simpa [c, hv] using hcol ⟨v, hv⟩
    · simp [c, hv]
  have hr (v : Vertex G) : r v ∈ (rowCode CB).carrier := by
    by_cases hv : vertexColor v = side
    · simpa [r, hv] using hrow ⟨v, hv⟩
    · simp [r, hv]
  have hcorner (v : Vertex G) (hv : vertexColor v = side) :
      h.cornerWord L R v = restrictCorner L R v (w v.2.1) := by
    change (fromPatches L R side c r).cornerWord L R v = _
    rw [fromPatches_cornerWord L R side c r v hv]
    simpa [c, r, hv] using hsum ⟨v, hv⟩
  obtain ⟨hword, hpar⟩ := wordOnColor_and_parity_of_classCorners L R h side w hcorner
  refine ⟨h, fromPatches_respectsCodes L R side c r hc hr, hword, hpar, (le_div_iff₀ ha).mpr ?_⟩
  calc
    _ = a * (∑ v, if vertexColor v = side then activeDegree L R h.activeEdges v else 0) := by
      rw [sum_activeDegree_color]
      ring
    _ ≤ ∑ v, if vertexColor v = side then (HammingWeight (restrictCorner L R v (w v.2.1)) : ℝ) else 0 := by
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro v _
      by_cases hv : vertexColor v = side
      · rw [if_pos hv, if_pos hv, degree_eq_activeRows_add_columns L R h v (c v) (r v)
          (fromPatches_leftAt L R side c r v hv) (fromPatches_rightAt L R side c r v hv)]
        simpa [c, r, hv] using hcost ⟨v, hv⟩
      · simp [hv]
    _ = _ := sum_cornerWeight_color_byClass L R side w

/-- A single word on both vertex classes gives the parity-consistent
assignment used in the distance bound. -/
theorem exists_initial (side : Bool) (w : Bits (Face A B G)) {CA : LinearCode Bit A} {CB : LinearCode Bit B}
    {a : ℝ} (ha : 0 < a) (he : HasProductExpansion CA CB a)
    (hw : ∀ v, vertexColor v = side → restrictCorner L R v w ∈ (dualTensorCode CA CB).carrier) :
    ∃ h : LineWords A B G, h.RespectsCodes CA CB ∧ h.wordOnColor L R side = w ∧
      (∀ p, h.faceParity L R p = 0) ∧ (h.activeEdges.card : ℝ) ≤ 2 * HammingWeight w / a := by
  obtain ⟨h, hcodes, hword, hpar, hcost⟩ := exists_initial_of_classWords L R side (fun _ => w) ha he hw
  refine ⟨h, hcodes, hword, fun p => (congrFun hpar p).trans (bit_add_self (w p)), ?_⟩
  simpa only [two_mul] using hcost

end LineWords

end

end QLDPCEncoding.Tanner
