import QLDPCEncoding.TannerGauge

/-!
# Line words outside the visible mismatch

Masking by a face word erases the four side values on every face in its
support. An update that does not improve the mismatch has at least half
of its support outside that mismatch.
-/

namespace QLDPCEncoding.Tanner

open QEC.Coding
open scoped BigOperators

noncomputable section

/-- Read the bits of `w` on coordinates where `mask` is zero. -/
def maskWord {I : Type*} (mask w : Bits I) : Bits I :=
  fun p => if mask p = 0 then w p else 0

private theorem bitIndicator_mask_balance (b c : Bit) :
    LineWords.bitIndicator c + LineWords.bitIndicator (b + c) =
      LineWords.bitIndicator b + 2 * LineWords.bitIndicator (if b = 0 then c else 0) := by
  have hbit : ∀ x : Bit, x = 0 ∨ x = 1 := by decide
  rcases hbit b with rfl | rfl <;> rcases hbit c with rfl | rfl <;>
    norm_num [LineWords.bitIndicator, show (1 : Bit) + 1 = 0 by decide] <;> decide

theorem weight_mask_balance {I : Type*} [Fintype I] [DecidableEq I] (z f : Bits I) :
    (HammingWeight f : ℝ) + HammingWeight (z + f) =
      (HammingWeight z : ℝ) + 2 * (HammingWeight (maskWord z f) : ℝ) := by
  simp only [LineWords.weight_eq_sum, Finset.mul_sum, ← Finset.sum_add_distrib, Pi.add_apply, maskWord]
  exact Finset.sum_congr rfl fun p _ => bitIndicator_mask_balance (z p) (f p)

theorem weight_le_two_mul_maskWeight {I : Type*} [Fintype I] [DecidableEq I] (z f : Bits I)
    (h : HammingWeight z ≤ HammingWeight (z + f)) :
    (HammingWeight f : ℝ) ≤ 2 * (HammingWeight (maskWord z f) : ℝ) := by
  have hbalance := weight_mask_balance z f
  have hreal : (HammingWeight z : ℝ) ≤ HammingWeight (z + f) := by exact_mod_cast h
  linarith only [hbalance, hreal]

variable {A B G : Type} [Group G] [DecidableEq G] (L : PairedLabels A G) (R : PairedLabels B G)

namespace LineWords

variable (h : LineWords A B G) (z : Bits (Face A B G))

/-- Erase side values on the support of the visible face word. -/
def maskAtZeros : LineWords A B G where
  left e b := if z (faceAt L R (leftEnd L false e) e.2.1 b) = 0 then h.left e b else 0
  right e a := if z (faceAt L R (rightEnd R false e) a e.2.1) = 0 then h.right e a else 0

theorem maskAtZeros_leftValue (p : Face A B G) (j : Bool) :
    (h.maskAtZeros L R z).leftValue R p j = if z p = 0 then h.leftValue R p j else 0 := by
  have hp : faceAt L R (leftEnd L false (leftFaceEdge R p j)) (leftFaceEdge R p j).2.1
      (if j then R.inverse p.2.1 else p.2.1) = p := by
    rw [leftEnd_leftFaceEdge]
    exact faceAt_faceVertex L R false j p
  simp only [leftValue, maskAtZeros, hp]

theorem maskAtZeros_rightValue (p : Face A B G) (i : Bool) :
    (h.maskAtZeros L R z).rightValue L p i = if z p = 0 then h.rightValue L p i else 0 := by
  have hp : faceAt L R (rightEnd R false (rightFaceEdge L p i))
      (if i then L.inverse p.1 else p.1) (rightFaceEdge L p i).2.1 = p := by
    rw [rightEnd_rightFaceEdge]
    exact faceAt_faceVertex L R i false p
  simp only [rightValue, maskAtZeros, hp]

theorem maskAtZeros_faceParity : (h.maskAtZeros L R z).faceParity L R = maskWord z (h.faceParity L R) := by
  funext p
  by_cases hp : z p = 0 <;> simp [faceParity, maskAtZeros_leftValue, maskAtZeros_rightValue, maskWord, hp]

variable [Fintype A] [Fintype B] [Fintype G] [DecidableEq A] [DecidableEq B]

theorem maskAtZeros_cornerWord (v : Vertex G) :
    (h.maskAtZeros L R z).cornerWord L R v = maskWord (restrictCorner L R v z) (h.cornerWord L R v) := by
  funext ⟨a, b⟩
  change (h.maskAtZeros L R z).left (leftAt L v a) b + (h.maskAtZeros L R z).right (rightAt R v b) a = _
  rw [← (h.maskAtZeros L R z).leftValue_faceAt L R v a b, ← (h.maskAtZeros L R z).rightValue_faceAt L R v a b,
    h.maskAtZeros_leftValue, h.maskAtZeros_rightValue]
  by_cases hp : z (faceAt L R v a b) = 0 <;>
    simp [maskWord, restrictCorner, cornerWord, hp, leftValue_faceAt, rightValue_faceAt]

theorem maskAtZeros_activeEdges_subset : (h.maskAtZeros L R z).activeEdges ⊆ h.activeEdges := by
  intro e he
  rw [mem_activeEdges] at he ⊢
  rcases e with e | e
  · change (h.maskAtZeros L R z).left e ≠ 0 at he
    change h.left e ≠ 0
    intro hzero
    apply he
    funext b
    simp [maskAtZeros, hzero]
  · change (h.maskAtZeros L R z).right e ≠ 0 at he
    change h.right e ≠ 0
    intro hzero
    apply he
    funext a
    simp [maskAtZeros, hzero]

end LineWords

variable [Fintype A] [Fintype B] [Fintype G] [DecidableEq A] [DecidableEq B]

theorem weight_extendCorner (v : Vertex G) (w : Bits (A × B)) :
    (HammingWeight (extendCorner L R v w) : ℝ) = HammingWeight w := by
  let e := (L.corner_involutive R v.1 v.2.1).toPerm
  calc
    _ = ∑ p : Face A B G, LineWords.bitIndicator (extendCorner L R v w (L.corner R v.1 v.2.1 p)) := by
      rw [LineWords.weight_eq_sum]
      exact (Equiv.sum_comp e (fun p => LineWords.bitIndicator (extendCorner L R v w p))).symm
    _ = ∑ p : Face A B G, if p.2.2 = v.2.2 then LineWords.bitIndicator (w (p.1, p.2.1)) else 0 := by
      apply Finset.sum_congr rfl
      intro p _
      rw [extendCorner_apply, L.corner_involutive R v.1 v.2.1 p]
      by_cases hp : p.2.2 = v.2.2 <;> simp [hp, LineWords.bitIndicator]
    _ = _ := by
      simp only [LineWords.weight_eq_sum, Fintype.sum_prod_type, Finset.sum_ite_eq', Finset.mem_univ, if_true]

theorem maskWord_extendCorner (v : Vertex G) (z : Bits (Face A B G)) (w : Bits (A × B)) :
    maskWord z (extendCorner L R v w) = extendCorner L R v (maskWord (restrictCorner L R v z) w) := by
  funext p
  let q := L.corner R v.1 v.2.1 p
  by_cases hp : q.2.2 = v.2.2
  · change (L.corner R v.1 v.2.1 p).2.2 = v.2.2 at hp
    have hv : faceVertex L R v.1 v.2.1 p = v := by
      rcases v with ⟨i, j, g⟩
      simp [faceVertex, show (L.corner R i j p).2.2 = g from hp]
    have hf := faceAt_faceVertex L R v.1 v.2.1 p
    rw [hv] at hf
    change (if z p = 0 then extendCorner L R v w p else 0) = _
    simp only [extendCorner_apply, if_pos hp, maskWord, restrictCorner, hf]
  · simp [maskWord, extendCorner_apply, show (L.corner R v.1 v.2.1 p).2.2 ≠ v.2.2 from hp]

theorem weight_corner_le_two_mul_maskWeight (v : Vertex G) (z : Bits (Face A B G)) (w : Bits (A × B))
    (h : HammingWeight z ≤ HammingWeight (z + extendCorner L R v w)) :
    (HammingWeight w : ℝ) ≤ 2 * (HammingWeight (maskWord (restrictCorner L R v z) w) : ℝ) := by
  have hweight := weight_le_two_mul_maskWeight z (extendCorner L R v w) h
  simpa only [maskWord_extendCorner, weight_extendCorner] using hweight

/-- A move's improvement test only reads the faces of its own grid. -/
theorem cornerImproves_iff (v : Vertex G) (z : Bits (Face A B G)) (w : Bits (A × B)) :
    HammingWeight (z + extendCorner L R v w) < HammingWeight z ↔
      HammingWeight (restrictCorner L R v z + w) < HammingWeight (restrictCorner L R v z) := by
  have hp := weight_mask_balance z (extendCorner L R v w)
  have hlocal := weight_mask_balance (restrictCorner L R v z) w
  rw [maskWord_extendCorner, weight_extendCorner, weight_extendCorner] at hp
  constructor
  · intro hg
    have hg' : (HammingWeight (z + extendCorner L R v w) : ℝ) < HammingWeight z := by exact_mod_cast hg
    have h : (HammingWeight (restrictCorner L R v z + w) : ℝ) < HammingWeight (restrictCorner L R v z) := by
      linarith only [hp, hlocal, hg']
    exact_mod_cast h
  · intro hl
    have hl' : (HammingWeight (restrictCorner L R v z + w) : ℝ) < HammingWeight (restrictCorner L R v z) := by
      exact_mod_cast hl
    have h : (HammingWeight (z + extendCorner L R v w) : ℝ) < HammingWeight z := by
      linarith only [hp, hlocal, hl']
    exact_mod_cast h

end

end QLDPCEncoding.Tanner
