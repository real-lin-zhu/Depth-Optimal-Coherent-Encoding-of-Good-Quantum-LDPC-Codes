import QLDPCEncoding.TannerPatches

/-!
# Tensor changes at a vertex and minimum line assignments

Add the same tensor word to both incident parts at one vertex. Each of its
faces gets two equal changes. The represented physical word changes by
the corresponding check if the vertex is in the opposite color.
-/

namespace QLDPCEncoding.Tanner

open QEC.Coding QEC.Coding.QuantumTanner
open scoped BigOperators

noncomputable section

variable {A B G : Type} [Group G] [DecidableEq G] (L : PairedLabels A G) (R : PairedLabels B G)

private def cornerValue (v : Vertex G) (z : Bits (A × B)) (i j : Bool) (p : Face A B G) : Bit :=
  if faceVertex L R i j p = v then z ((L.corner R i j p).1, (L.corner R i j p).2.1) else 0

/-- Put one local word on the faces of its vertex and zero elsewhere. -/
def extendCorner (v : Vertex G) : Bits (A × B) →ₗ[Bit] Bits (Face A B G) where
  toFun z p := cornerValue L R v z v.1 v.2.1 p
  map_add' x y := by
    funext p
    simp only [cornerValue, Pi.add_apply]
    split <;> simp
  map_smul' a x := by
    funext p
    simp only [cornerValue, Pi.smul_apply, RingHom.id_apply]
    split <;> simp

theorem extendCorner_apply (v : Vertex G) (z : Bits (A × B)) (p : Face A B G) :
    extendCorner L R v z p = if (L.corner R v.1 v.2.1 p).2.2 = v.2.2 then
      z ((L.corner R v.1 v.2.1 p).1, (L.corner R v.1 v.2.1 p).2.1) else 0 := by
  rcases v with ⟨i, j, g⟩
  change cornerValue L R (i, j, g) z i j p = _
  simp [cornerValue, faceVertex]

private theorem cornerValue_eq (v : Vertex G) (z : Bits (A × B)) (i j : Bool) (p : Face A B G) :
    cornerValue L R v z i j p = if i = v.1 ∧ j = v.2.1 then extendCorner L R v z p else 0 := by
  by_cases h : i = v.1 ∧ j = v.2.1
  · obtain ⟨rfl, rfl⟩ := h
    rw [if_pos ⟨rfl, rfl⟩]
    rfl
  · have hn : faceVertex L R i j p ≠ v := fun he =>
      h ⟨congrArg Prod.fst he, congrArg (fun u : Vertex G => u.2.1) he⟩
    simp [cornerValue, hn, h]

namespace LineWords

variable [Fintype A] [Fintype B] [Fintype G] [DecidableEq A] [DecidableEq B]
  (h : LineWords A B G) (v : Vertex G) (z : Bits (A × B))

/-- Add a local tensor to both kinds of line at one vertex. -/
def transferAt : LineWords A B G where
  left e := h.left e + if leftEnd L v.1 e = v then rowRestriction (leftLabel L v.1 e.2.1) z else 0
  right e := h.right e + if rightEnd R v.2.1 e = v then columnRestriction (rightLabel R v.2.1 e.2.1) z else 0

theorem transferAt_leftAt (a : A) :
    (transferAt L R h v z).left (leftAt L v a) = h.left (leftAt L v a) + rowRestriction a z := by
  simp only [transferAt, leftEnd_leftAt, if_true, leftLabel_leftAt]

theorem transferAt_rightAt (b : B) :
    (transferAt L R h v z).right (rightAt R v b) = h.right (rightAt R v b) + columnRestriction b z := by
  simp only [transferAt, rightEnd_rightAt, if_true, rightLabel_rightAt]

theorem transferAt_leftValue (p : Face A B G) (j : Bool) :
    (transferAt L R h v z).leftValue R p j = h.leftValue R p j +
      if j = v.2.1 then extendCorner L R v z p else 0 := by
  have he : (transferAt L R h v z).leftValue R p j = h.leftValue R p j + cornerValue L R v z v.1 j p := by
    simp only [transferAt, leftValue, Pi.add_apply, leftEnd_leftFaceEdge]
    by_cases hv : faceVertex L R v.1 j p = v <;>
      simp [cornerValue, hv, leftFaceEdge, leftLabel, PairedLabels.corner, rowRestriction]
  simp only [he, cornerValue_eq, eq_self, true_and]

theorem transferAt_rightValue (p : Face A B G) (i : Bool) :
    (transferAt L R h v z).rightValue L p i = h.rightValue L p i +
      if i = v.1 then extendCorner L R v z p else 0 := by
  have he : (transferAt L R h v z).rightValue L p i = h.rightValue L p i + cornerValue L R v z i v.2.1 p := by
    simp only [transferAt, rightValue, Pi.add_apply, rightEnd_rightFaceEdge]
    by_cases hv : faceVertex L R i v.2.1 p = v <;>
      simp [cornerValue, hv, rightFaceEdge, rightLabel, PairedLabels.corner, columnRestriction]
  simp only [he, cornerValue_eq, eq_self, and_true]

theorem transferAt_faceParity (p : Face A B G) :
    (transferAt L R h v z).faceParity L R p = h.faceParity L R p := by
  let d := extendCorner L R v z p
  have hm (i : Bool) : (if false = i then d else 0) + (if true = i then d else 0) = d := by
    cases i <;> simp
  simp only [faceParity, transferAt_leftValue, transferAt_rightValue]
  calc
    _ = h.faceParity L R p + (((if false = v.2.1 then d else 0) + (if true = v.2.1 then d else 0)) +
        ((if false = v.1 then d else 0) + (if true = v.1 then d else 0))) := by
      dsimp only [faceParity, d]
      abel
    _ = _ := by simp only [hm, bit_add_self, add_zero, faceParity]

theorem transferAt_wordOnColor (side : Bool) :
    (transferAt L R h v z).wordOnColor L R side = h.wordOnColor L R side +
      if vertexColor v = side then 0 else extendCorner L R v z := by
  funext p
  let d := extendCorner L R v z p
  have hm : (if false = v.2.1 then d else 0) + (if side = v.1 then d else 0) =
      if vertexColor v = side then 0 else d := by
    rcases v with ⟨i, j, g⟩
    cases i <;> cases j <;> cases side <;> simp [vertexColor, bit_add_self]
  simp only [wordOnColor, Pi.add_apply, transferAt_leftValue, transferAt_rightValue]
  conv_rhs => rw [show (if vertexColor v = side then (0 : Bits (Face A B G)) else extendCorner L R v z) p =
      (if vertexColor v = side then 0 else d) by split <;> rfl, ← hm]
  dsimp only [d]
  abel

theorem transferAt_respectsCodes {CA : LinearCode Bit A} {CB : LinearCode Bit B}
    (hh : h.RespectsCodes CA CB) (hz : z ∈ (tensorCode CA CB).carrier) :
    (transferAt L R h v z).RespectsCodes CA CB := by
  obtain ⟨hc, hr⟩ := (mem_tensorCode CA CB z).mp hz
  constructor
  · intro e
    change h.left e + (if leftEnd L v.1 e = v then rowRestriction (leftLabel L v.1 e.2.1) z else 0) ∈ CB.carrier
    apply CB.carrier.add_mem (hh.1 e)
    split
    · exact hr _
    · exact CB.carrier.zero_mem
  · intro e
    change h.right e + (if rightEnd R v.2.1 e = v then columnRestriction (rightLabel R v.2.1 e.2.1) z else 0) ∈ CA.carrier
    apply CA.carrier.add_mem (hh.2 e)
    split
    · exact hc _
    · exact CA.carrier.zero_mem

private theorem incidence_inl (e : LeftEdge A G) :
    incidence L R (.inl e) v = if leftEnd L v.1 e = v then 1 else 0 := by
  simp only [incidence, Fintype.sum_bool, edgeEnd, Sum.elim_inl]
  rcases v with ⟨i, j, g⟩
  cases i <;> simp [leftEnd]

private theorem incidence_inr (e : RightEdge B G) :
    incidence L R (.inr e) v = if rightEnd R v.2.1 e = v then 1 else 0 := by
  simp only [incidence, Fintype.sum_bool, edgeEnd, Sum.elim_inr]
  rcases v with ⟨i, j, g⟩
  cases j <;> simp [rightEnd]

/-- The total change in the number of active edges is the change in the
active degree of the modified vertex. -/
theorem transferAt_activeEdges :
    let s := (transferAt L R h v z).activeEdges
    (s.card : ℝ) - h.activeEdges.card = activeDegree L R s v - activeDegree L R h.activeEdges v := by
  let s := (transferAt L R h v z).activeEdges
  change (s.card : ℝ) - h.activeEdges.card = activeDegree L R s v - activeDegree L R h.activeEdges v
  have hsum (t : Finset (Edge A B G)) :
      activeDegree L R t v = ∑ e, activeIndicator t e * incidence L R e v := by
    rw [← sum_active_incidence, sum_active_mul t (fun e => incidence L R e v)]
  rw [← sum_activeIndicator s, ← sum_activeIndicator h.activeEdges, hsum, hsum,
    ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro e _
  rw [← sub_mul]
  rcases e with e | e
  · rw [incidence_inl]
    by_cases he : leftEnd L v.1 e = v
    · simp [he]
    · have hi : activeIndicator s (.inl e) = activeIndicator h.activeEdges (.inl e) := by
        simp [activeIndicator, s, IsActive, transferAt, he]
      simp [hi]
  · rw [incidence_inr]
    by_cases he : rightEnd R v.2.1 e = v
    · simp [he]
    · have hi : activeIndicator s (.inr e) = activeIndicator h.activeEdges (.inr e) := by
        simp [activeIndicator, s, IsActive, transferAt, he]
      simp [hi]

theorem exists_transfer_to_decomposition (v : Vertex G) {CA : LinearCode Bit A} {CB : LinearCode Bit B}
    (hh : h.RespectsCodes CA CB) (c r : Bits (A × B)) (hc : c ∈ (columnCode CA).carrier)
    (hr : r ∈ (rowCode CB).carrier) (hsum : c + r = h.cornerWord L R v) :
    ∃ z ∈ (tensorCode CA CB).carrier,
      activeDegree L R (transferAt L R h v z).activeEdges v = (activeColumns c : ℝ) + activeRows r := by
  let c₀ (p : A × B) := h.right (rightAt R v p.2) p.1
  let r₀ (p : A × B) := h.left (leftAt L v p.1) p.2
  have hsum' : c + r = c₀ + r₀ := hsum.trans (add_comm _ _)
  let z := c + c₀
  have hz : z = r + r₀ := by
    change c + c₀ = r + r₀
    calc
      _ = (c + c₀) + ((r + r) + (r₀ + r₀)) := by rw [binary_add_self, binary_add_self, zero_add, add_zero]
      _ = ((c + r) + (c₀ + r₀)) + (r + r₀) := by abel
      _ = _ := by rw [hsum', binary_add_self, zero_add]
  have hcz : z ∈ (columnCode CA).carrier := (columnCode CA).carrier.add_mem hc (fun b => hh.2 (rightAt R v b))
  have hrz : z ∈ (rowCode CB).carrier := by
    rw [hz]
    exact (rowCode CB).carrier.add_mem hr (fun a => hh.1 (leftAt L v a))
  refine ⟨z, ⟨hcz, hrz⟩, degree_eq_activeRows_add_columns L R _ v c r ?_ ?_⟩
  · intro a
    rw [transferAt_leftAt, hz, map_add]
    change h.left (leftAt L v a) + (rowRestriction a r + h.left (leftAt L v a)) = _
    rw [add_left_comm, binary_add_self, add_zero]
  · intro b
    rw [transferAt_rightAt]
    change h.right (rightAt R v b) + columnRestriction b (c + c₀) = _
    rw [map_add]
    change h.right (rightAt R v b) + (columnRestriction b c + h.right (rightAt R v b)) = _
    rw [add_left_comm, binary_add_self, add_zero]

def RepresentsCoset (CA : LinearCode Bit A) (CB : LinearCode Bit B) (S : Submodule Bit (Bits (Face A B G)))
    (side : Bool) (w : Bits (Face A B G)) (defect : Bits (Face A B G) := 0) : Prop :=
  h.RespectsCodes CA CB ∧ (∀ p, h.faceParity L R p = defect p) ∧ h.wordOnColor L R side + w ∈ S

theorem transferAt_representsCoset {CA : LinearCode Bit A} {CB : LinearCode Bit B}
    {S : Submodule Bit (Bits (Face A B G))} {side : Bool} {w defect : Bits (Face A B G)}
    (hh : h.RepresentsCoset L R CA CB S side w defect) (hz : z ∈ (tensorCode CA CB).carrier)
    (hst : vertexColor v ≠ side → extendCorner L R v z ∈ S) :
    (transferAt L R h v z).RepresentsCoset L R CA CB S side w defect := by
  refine ⟨transferAt_respectsCodes L R h v z hh.1 hz, ?_, ?_⟩
  · intro p
    rw [transferAt_faceParity]
    exact hh.2.1 p
  · rw [transferAt_wordOnColor]
    by_cases hv : vertexColor v = side
    · simpa only [if_pos hv, add_zero] using hh.2.2
    · rw [if_neg hv, add_right_comm]
      exact S.add_mem hh.2.2 (hst hv)

/-- Minimizing the active edge count in a represented stabilizer coset
with prescribed face defect produces locally minimal decompositions. -/
theorem exists_locallyMinimal_coset {CA : LinearCode Bit A} {CB : LinearCode Bit B}
    {S : Submodule Bit (Bits (Face A B G))} {side : Bool} {w defect : Bits (Face A B G)}
    (h₀ : LineWords A B G) (hinit : h₀.RepresentsCoset L R CA CB S side w defect)
    (hst : ∀ v, vertexColor v ≠ side → ∀ z ∈ (tensorCode CA CB).carrier, extendCorner L R v z ∈ S) :
    ∃ h : LineWords A B G, h.RepresentsCoset L R CA CB S side w defect ∧ h.LocallyLineMinimal L R CA CB ∧
      h.activeEdges.card ≤ h₀.activeEdges.card := by
  classical
  have hsome : ∃ n, ∃ h : LineWords A B G,
      h.RepresentsCoset L R CA CB S side w defect ∧ h.activeEdges.card = n := ⟨h₀.activeEdges.card, h₀, hinit, rfl⟩
  obtain ⟨h, hh, hn⟩ := Nat.find_spec hsome
  have hmin (h' : LineWords A B G) (hh' : h'.RepresentsCoset L R CA CB S side w defect) :
      h.activeEdges.card ≤ h'.activeEdges.card := by
    rw [hn]
    exact Nat.find_min' hsome ⟨h', hh', rfl⟩
  refine ⟨h, hh, ?_, hmin h₀ hinit⟩
  intro v c r hc hr hs
  obtain ⟨z, hz, hd⟩ := exists_transfer_to_decomposition L R h v hh.1 c r hc hr hs
  have hh' := transferAt_representsCoset L R h v z hh hz (fun hv => hst v hv z hz)
  have hN : (h.activeEdges.card : ℝ) ≤ (transferAt L R h v z).activeEdges.card := by
    exact_mod_cast hmin _ hh'
  have he := transferAt_activeEdges L R h v z
  dsimp only at he
  rw [hd] at he
  linarith only [hN, he]

end LineWords

end

end QLDPCEncoding.Tanner
