import QLDPCEncoding.TannerIncidence
import QEC.Coding.Core.Definitions

/-!
# Face parity of an assignment of line words

An edge carries one word across the other label axis. The word uses the
same transverse labels at both endpoints of the edge. Even face parity
gives the local upper bounds for distance. A face with odd parity contributes
an extra unit to those bounds for each incident edge or corner.
-/

namespace QLDPCEncoding.Tanner

open QEC.Coding
open scoped BigOperators

noncomputable section

structure LineWords (A B G : Type*) where
  left : LeftEdge A G → Bits B
  right : RightEdge B G → Bits A

namespace LineWords

variable {A B G : Type*} (h : LineWords A B G)

def IsActive : Edge A B G → Prop := Sum.elim (fun e => h.left e ≠ 0) (fun e => h.right e ≠ 0)

variable [Fintype A] [Fintype B] [Fintype G] [DecidableEq A] [DecidableEq B] [DecidableEq G]

def activeEdges : Finset (Edge A B G) := by
  classical
  exact Finset.univ.filter h.IsActive

@[simp] theorem mem_activeEdges (e : Edge A B G) : e ∈ h.activeEdges ↔ h.IsActive e := by
  simp [activeEdges]

variable [Group G] (L : PairedLabels A G) (R : PairedLabels B G)

def leftValue (p : Face A B G) (j : Bool) : Bit :=
  h.left (leftFaceEdge R p j) (if j then R.inverse p.2.1 else p.2.1)

def rightValue (p : Face A B G) (i : Bool) : Bit :=
  h.right (rightFaceEdge L p i) (if i then L.inverse p.1 else p.1)

def faceParity (p : Face A B G) : Bit :=
  h.leftValue R p false + h.leftValue R p true + h.rightValue L p false + h.rightValue L p true

def cornerWord (v : Vertex G) : Bits (A × B) :=
  fun p => h.left (leftAt L v p.1) p.2 + h.right (rightAt R v p.2) p.1

theorem leftValue_faceAt (v : Vertex G) (a : A) (b : B) :
    h.leftValue R (faceAt L R v a b) v.2.1 = h.left (leftAt L v a) b := by
  simp only [leftValue, leftFaceEdge_faceAt]
  rcases v with ⟨i, j, x⟩
  cases j <;> simp [faceAt, PairedLabels.corner, R.involutive b]

theorem rightValue_faceAt (v : Vertex G) (a : A) (b : B) :
    h.rightValue L (faceAt L R v a b) v.1 = h.right (rightAt R v b) a := by
  simp only [rightValue, rightFaceEdge_faceAt]
  rcases v with ⟨i, j, x⟩
  cases i <;> simp [faceAt, PairedLabels.corner, L.involutive a]

theorem faceParity_split (p : Face A B G) (i j : Bool) :
    h.faceParity L R p = (h.leftValue R p j + h.rightValue L p i) +
      (h.leftValue R p (!j) + h.rightValue L p (!i)) := by
  cases i <;> cases j <;> simp only [faceParity, Bool.not_true, Bool.not_false] <;> ac_rfl

theorem faceParity_at_vertex (v : Vertex G) (a : A) (b : B) :
    h.faceParity L R (faceAt L R v a b) = h.cornerWord L R v (a, b) +
      (h.leftValue R (faceAt L R v a b) (!v.2.1) + h.rightValue L (faceAt L R v a b) (!v.1)) := by
  rw [h.faceParity_split L R _ v.1 v.2.1, h.leftValue_faceAt L R, h.rightValue_faceAt L R]
  rfl

private theorem leftIndicator_of_nonzero (p : Face A B G) (j : Bool) (he : h.leftValue R p j ≠ 0) :
    activeIndicator h.activeEdges (.inl (leftFaceEdge R p j)) = 1 := by
  have hm : Sum.inl (leftFaceEdge R p j) ∈ h.activeEdges := by
    apply (h.mem_activeEdges _).mpr
    intro hz
    exact he (by simp [leftValue, show h.left (leftFaceEdge R p j) = 0 from hz])
  simp [activeIndicator, hm]

private theorem rightIndicator_of_nonzero (p : Face A B G) (i : Bool) (he : h.rightValue L p i ≠ 0) :
    activeIndicator h.activeEdges (.inr (rightFaceEdge L p i)) = 1 := by
  have hm : Sum.inr (rightFaceEdge L p i) ∈ h.activeEdges := by
    apply (h.mem_activeEdges _).mpr
    intro hz
    exact he (by simp [rightValue, show h.right (rightFaceEdge L p i) = 0 from hz])
  simp [activeIndicator, hm]

def bitIndicator (b : Bit) : ℝ := if b = 0 then 0 else 1

theorem bitIndicator_nonneg (b : Bit) : 0 ≤ bitIndicator b := by
  by_cases h : b = 0 <;> simp [bitIndicator, h]

theorem weight_eq_sum {I : Type*} [Fintype I] [DecidableEq I] (f : Bits I) :
    (HammingWeight f : ℝ) = ∑ i, bitIndicator (f i) := by
  change ((hammingSupport f).card : ℝ) = _
  rw [← sum_activeIndicator (hammingSupport f)]
  apply Finset.sum_congr rfl
  intro i _
  by_cases he : f i = 0 <;> simp [bitIndicator, hammingSupport, activeIndicator, he]

private theorem bitIndicator_le {a : Bit} {m : ℝ} (hm : 0 ≤ m) (h : a ≠ 0 → 1 ≤ m) : bitIndicator a ≤ m := by
  by_cases ha : a = 0
  · simpa [bitIndicator, ha] using hm
  · simpa [bitIndicator, ha] using h ha

private theorem bitIndicator_le_three {a b c d : Bit} {u v w : ℝ}
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hw : 0 ≤ w)
    (hb : b ≠ 0 → u = 1) (hc : c ≠ 0 → v = 1) (hd : d ≠ 0 → w = 1) :
    bitIndicator a ≤ u + v + w + bitIndicator ((a + b) + (c + d)) := by
  have hsum := add_nonneg (add_nonneg hu hv) hw
  apply bitIndicator_le (add_nonneg hsum (bitIndicator_nonneg _))
  intro ha
  by_cases hpar : (a + b) + (c + d) = 0
  · rw [bitIndicator, if_pos hpar, add_zero]
    have hother : b ≠ 0 ∨ c ≠ 0 ∨ d ≠ 0 := by
      by_contra! hz
      exact ha (by simpa only [hz.1, hz.2.1, hz.2.2, add_zero] using hpar)
    rcases hother with ht | ht | ht
    · rw [hb ht]; linarith only [hv, hw]
    · rw [hc ht]; linarith only [hu, hw]
    · rw [hd ht]; linarith only [hu, hv]
  · rw [bitIndicator, if_neg hpar]
    exact le_add_of_nonneg_left hsum

/-- The mass of a face word on the faces incident to one labelled edge. -/
def edgeFaceWeight (d : Bits (Face A B G)) : Edge A B G → ℝ :=
  Sum.elim
    (fun e => ∑ b, bitIndicator (d (faceAt L R (leftEnd L false e) e.2.1 b)))
    (fun e => ∑ a, bitIndicator (d (faceAt L R (rightEnd R false e) a e.2.1)))

/-- The mass of a face word on the grid of a vertex. -/
def cornerFaceWeight (d : Bits (Face A B G)) (v : Vertex G) : ℝ :=
  ∑ a, ∑ b, bitIndicator (d (faceAt L R v a b))

theorem cornerWeight_le_oppositeCount_add_defect (v : Vertex G) :
    (HammingWeight (h.cornerWord L R v) : ℝ) ≤
      oppositeCount L R h.activeEdges v + cornerFaceWeight L R (h.faceParity L R) v := by
  simp only [weight_eq_sum, Fintype.sum_prod_type, oppositeCount, cornerFaceWeight, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro a _
  apply Finset.sum_le_sum
  intro b _
  let p := faceAt L R v a b
  have hb := bitIndicator_le_three (a := h.cornerWord L R v (a, b)) (d := 0)
    (activeIndicator_nonneg h.activeEdges _) (activeIndicator_nonneg h.activeEdges _) le_rfl
    (h.leftIndicator_of_nonzero R p (!v.2.1)) (h.rightIndicator_of_nonzero L p (!v.1))
    (fun hne => (hne rfl).elim)
  have hp : h.faceParity L R p =
      (h.cornerWord L R v (a, b) + h.leftValue R p (!v.2.1)) + h.rightValue L p (!v.1) :=
    (h.faceParity_at_vertex L R v a b).trans (add_assoc _ _ _).symm
  simp only [add_zero] at hb
  rw [← hp] at hb
  exact hb

theorem leftWeight_le_parallel_add_defect (e : LeftEdge A G) :
    (HammingWeight (h.left e) : ℝ) ≤ parallelCount L R h.activeEdges (.inl e) +
      rightCount R h.activeEdges (leftEnd L false e) + rightCount R h.activeEdges (leftEnd L true e) +
      edgeFaceWeight L R (h.faceParity L R) (.inl e) := by
  simp only [weight_eq_sum, parallelCount, edgeFaceWeight, Sum.elim_inl, rightCount, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro b _
  let v := leftEnd L false e
  let p := faceAt L R v e.2.1 b
  have hhere : h.leftValue R p e.1 = h.left e b := h.leftValue_faceAt L R v e.2.1 b
  have hnear : rightFaceEdge L p false = rightAt R (leftEnd L false e) b :=
    rightFaceEdge_faceAt L R v e.2.1 b
  have hfar : rightFaceEdge L p true = rightAt R (leftEnd L true e) b :=
    rightFaceEdge_faceAt_opposite L R v e.2.1 b
  have hp := h.faceParity_split L R p false e.1
  rw [hhere, Bool.not_false] at hp
  have hb := bitIndicator_le_three (a := h.left e b) (activeIndicator_nonneg h.activeEdges _)
    (activeIndicator_nonneg h.activeEdges _) (activeIndicator_nonneg h.activeEdges _)
    (h.rightIndicator_of_nonzero L p false) (h.leftIndicator_of_nonzero R p (!e.1))
    (h.rightIndicator_of_nonzero L p true)
  rw [← hp, hnear, hfar] at hb
  exact hb.trans_eq (by dsimp only [p, v]; ring)

theorem rightWeight_le_parallel_add_defect (e : RightEdge B G) :
    (HammingWeight (h.right e) : ℝ) ≤ parallelCount L R h.activeEdges (.inr e) +
      leftCount L h.activeEdges (rightEnd R false e) + leftCount L h.activeEdges (rightEnd R true e) +
      edgeFaceWeight L R (h.faceParity L R) (.inr e) := by
  simp only [weight_eq_sum, parallelCount, edgeFaceWeight, Sum.elim_inr, leftCount, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro a _
  let v := rightEnd R false e
  let p := faceAt L R v a e.2.1
  have hhere : h.rightValue L p e.1 = h.right e a := h.rightValue_faceAt L R v a e.2.1
  have hnear : leftFaceEdge R p false = leftAt L (rightEnd R false e) a :=
    leftFaceEdge_faceAt L R v a e.2.1
  have hfar : leftFaceEdge R p true = leftAt L (rightEnd R true e) a :=
    leftFaceEdge_faceAt_opposite L R v a e.2.1
  have hp := h.faceParity_split L R p e.1 false
  rw [hhere] at hp
  have hp' : h.faceParity L R p = (h.right e a + h.leftValue R p false) +
      (h.rightValue L p (!e.1) + h.leftValue R p true) := by
    simpa only [add_comm, Bool.not_false] using hp
  have hb := bitIndicator_le_three (a := h.right e a) (activeIndicator_nonneg h.activeEdges _)
    (activeIndicator_nonneg h.activeEdges _) (activeIndicator_nonneg h.activeEdges _)
    (h.leftIndicator_of_nonzero R p false) (h.rightIndicator_of_nonzero L p (!e.1))
    (h.leftIndicator_of_nonzero R p true)
  rw [← hp', hnear, hfar] at hb
  exact hb.trans_eq (by dsimp only [p, v]; ring)

def edgeWeight : Edge A B G → ℕ :=
  Sum.elim (fun e => HammingWeight (h.left e)) (fun e => HammingWeight (h.right e))

theorem edgeWeight_le_parallel_and_endpoints_add_defect (e : Edge A B G) :
    (h.edgeWeight e : ℝ) ≤ parallelCount L R h.activeEdges e +
      (∑ i : Bool, activeDegree L R h.activeEdges (edgeEnd L R i e)) +
      edgeFaceWeight L R (h.faceParity L R) e := by
  rcases e with e | e
  · have hw := h.leftWeight_le_parallel_add_defect L R e
    have hf := (leftCount_bounds L h.activeEdges (leftEnd L false e)).1
    have ht := (leftCount_bounds L h.activeEdges (leftEnd L true e)).1
    simp only [edgeWeight, edgeEnd, Sum.elim_inl, Fintype.sum_bool, activeDegree]
    linarith only [hw, hf, ht]
  · have hw := h.rightWeight_le_parallel_add_defect L R e
    have hf := (rightCount_bounds R h.activeEdges (rightEnd R false e)).1
    have ht := (rightCount_bounds R h.activeEdges (rightEnd R true e)).1
    simp only [edgeWeight, edgeEnd, Sum.elim_inr, Fintype.sum_bool, activeDegree]
    linarith only [hw, hf, ht]

variable (hpar : ∀ p, h.faceParity L R p = 0)

include hpar in
theorem cornerWeight_le_oppositeCount (v : Vertex G) :
    (HammingWeight (h.cornerWord L R v) : ℝ) ≤ oppositeCount L R h.activeEdges v := by
  simpa [cornerFaceWeight, hpar, bitIndicator] using h.cornerWeight_le_oppositeCount_add_defect L R v

include hpar in
theorem leftWeight_le_parallel_add (e : LeftEdge A G) :
    (HammingWeight (h.left e) : ℝ) ≤ parallelCount L R h.activeEdges (.inl e) +
      rightCount R h.activeEdges (leftEnd L false e) + rightCount R h.activeEdges (leftEnd L true e) := by
  simpa [edgeFaceWeight, hpar, bitIndicator] using h.leftWeight_le_parallel_add_defect L R e

include hpar in
theorem rightWeight_le_parallel_add (e : RightEdge B G) :
    (HammingWeight (h.right e) : ℝ) ≤ parallelCount L R h.activeEdges (.inr e) +
      leftCount L h.activeEdges (rightEnd R false e) + leftCount L h.activeEdges (rightEnd R true e) := by
  simpa [edgeFaceWeight, hpar, bitIndicator] using h.rightWeight_le_parallel_add_defect L R e

include hpar in
theorem edgeWeight_le_parallel_and_endpoints (e : Edge A B G) :
    (h.edgeWeight e : ℝ) ≤ parallelCount L R h.activeEdges e +
      ∑ i : Bool, activeDegree L R h.activeEdges (edgeEnd L R i e) := by
  cases e <;> simpa [edgeFaceWeight, hpar, bitIndicator] using
    h.edgeWeight_le_parallel_and_endpoints_add_defect L R _

end LineWords

end

end QLDPCEncoding.Tanner
