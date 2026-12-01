import QLDPCEncoding.TannerGauge

/-!
# Admissible physical changes at a vertex

A move adds a column array and a row array to the incident lines. Its
effect on the visible word is the extension of the sum of those arrays.
Its effect on a class readout is independent of the starting assignment.
-/

namespace QLDPCEncoding.Tanner

open QEC.Coding QEC.Coding.QuantumTanner

noncomputable section

variable {A B G : Type} [Fintype A] [Fintype B]

structure VertexMove (CA : LinearCode Bit A) (CB : LinearCode Bit B) where
  vertex : Vertex G
  columns : (columnCode (B := B) CA).carrier
  rows : (rowCode (A := A) CB).carrier

theorem VertexMove.exists_exhaustive_order [Fintype G] (CA : LinearCode Bit A) (CB : LinearCode Bit B) :
    ∃ order : List (VertexMove (G := G) CA CB), ∀ m, m ∈ order := by
  classical
  let address (m : VertexMove (G := G) CA CB) := (m.vertex, m.columns, m.rows)
  have haddress : Function.Injective address := by
    rintro ⟨v, c, r⟩ ⟨v', c', r'⟩ h
    obtain ⟨rfl, rfl, rfl⟩ : v = v' ∧ c = c' ∧ r = r' := by
      simpa only [address, Prod.mk.injEq] using h
    rfl
  let : Finite (VertexMove (G := G) CA CB) := Finite.of_injective address haddress
  letI : Fintype (VertexMove (G := G) CA CB) := Fintype.ofFinite _
  exact ⟨Finset.univ.toList, fun m => Finset.mem_toList.mpr (Finset.mem_univ m)⟩

variable [Group G] [DecidableEq G] (L : PairedLabels A G) (R : PairedLabels B G)
  {CA : LinearCode Bit A} {CB : LinearCode Bit B}

namespace VertexMove

def effect (m : VertexMove (G := G) CA CB) : Bits (Face A B G) :=
  extendCorner L R m.vertex (m.columns.val + m.rows.val)

def readout (m : VertexMove (G := G) CA CB) (side : Bool) : Bits (Face A B G) := fun p =>
  (if false = m.vertex.2.1 then extendCorner L R m.vertex m.rows.val p else 0) +
    (if side = m.vertex.1 then extendCorner L R m.vertex m.columns.val p else 0)

theorem exists_effect_at (v : Vertex G) {w : Bits (A × B)} (hw : w ∈ (dualTensorCode CA CB).carrier) :
    ∃ m : VertexMove (G := G) CA CB, m.vertex = v ∧ m.effect L R = extendCorner L R v w := by
  obtain ⟨c, hc, r, hr, hcr⟩ := Submodule.mem_sup.mp hw
  exact ⟨⟨v, ⟨c, hc⟩, ⟨r, hr⟩⟩, rfl, congrArg (extendCorner L R v) hcr⟩

end VertexMove

namespace LineWords

variable [Fintype G] [DecidableEq A] [DecidableEq B]
  (h : LineWords A B G) (m : VertexMove (G := G) CA CB)

def applyMove : LineWords A B G :=
  ⟨(h.transferAt L R m.vertex m.rows.val).left, (h.transferAt L R m.vertex m.columns.val).right⟩

private theorem applyMove_leftValue (p : Face A B G) (j : Bool) :
    (h.applyMove L R m).leftValue R p j = h.leftValue R p j +
      if j = m.vertex.2.1 then extendCorner L R m.vertex m.rows.val p else 0 :=
  transferAt_leftValue L R h m.vertex m.rows.val p j

private theorem applyMove_rightValue (p : Face A B G) (i : Bool) :
    (h.applyMove L R m).rightValue L p i = h.rightValue L p i +
      if i = m.vertex.1 then extendCorner L R m.vertex m.columns.val p else 0 :=
  transferAt_rightValue L R h m.vertex m.columns.val p i

theorem applyMove_faceParity : (h.applyMove L R m).faceParity L R = h.faceParity L R + m.effect L R := by
  funext p
  let r := extendCorner L R m.vertex m.rows.val p
  let c := extendCorner L R m.vertex m.columns.val p
  have hflags (i : Bool) (a : Bit) : (if false = i then a else 0) + (if true = i then a else 0) = a := by
    cases i <;> simp
  calc
    _ = h.faceParity L R p + (((if false = m.vertex.2.1 then r else 0) + (if true = m.vertex.2.1 then r else 0)) +
        ((if false = m.vertex.1 then c else 0) + (if true = m.vertex.1 then c else 0))) := by
      simp only [faceParity, applyMove_leftValue, applyMove_rightValue, r, c]
      abel
    _ = _ := by
      simp only [hflags, VertexMove.effect, map_add, Pi.add_apply]
      change h.faceParity L R p + (r + c) = h.faceParity L R p + (c + r)
      rw [add_comm r c]

theorem applyMove_wordOnColor (side : Bool) :
    (h.applyMove L R m).wordOnColor L R side = h.wordOnColor L R side + m.readout L R side := by
  funext p
  simp only [wordOnColor, Pi.add_apply, VertexMove.readout, applyMove_leftValue, applyMove_rightValue]
  abel

theorem applyMove_respectsCodes (hh : h.RespectsCodes CA CB) : (h.applyMove L R m).RespectsCodes CA CB := by
  constructor
  · intro e
    change h.left e + (if leftEnd L m.vertex.1 e = m.vertex then
      rowRestriction (leftLabel L m.vertex.1 e.2.1) m.rows.val else 0) ∈ CB.carrier
    apply CB.carrier.add_mem (hh.1 e)
    split
    · exact m.rows.prop _
    · exact CB.carrier.zero_mem
  · intro e
    change h.right e + (if rightEnd R m.vertex.2.1 e = m.vertex then
      columnRestriction (rightLabel R m.vertex.2.1 e.2.1) m.columns.val else 0) ∈ CA.carrier
    apply CA.carrier.add_mem (hh.2 e)
    split
    · exact m.columns.prop _
    · exact CA.carrier.zero_mem

theorem applyMove_activeEdges_card_le :
    (h.applyMove L R m).activeEdges.card ≤ h.activeEdges.card + (Fintype.card A + Fintype.card B) := by
  classical
  let left := Finset.univ.image (fun a : A => (Sum.inl (leftAt L m.vertex a) : Edge A B G))
  let right := Finset.univ.image (fun b : B => (Sum.inr (rightAt R m.vertex b) : Edge A B G))
  have hsub : (h.applyMove L R m).activeEdges ⊆ h.activeEdges ∪ (left ∪ right) := by
    intro e he
    by_cases ha : e ∈ h.activeEdges
    · exact Finset.mem_union_left _ ha
    · apply Finset.mem_union_right
      rcases e with e | e
      · have hzero : h.left e = 0 := not_not.mp (fun hne => ha ((h.mem_activeEdges _).mpr hne))
        have hne : (h.applyMove L R m).left e ≠ 0 := ((h.applyMove L R m).mem_activeEdges _).mp he
        have hv : leftEnd L m.vertex.1 e = m.vertex := by
          by_contra hn
          exact hne (by simp [applyMove, transferAt, hzero, hn])
        apply Finset.mem_union_left
        have hloc := leftAt_leftEnd L m.vertex.1 e
        rw [hv] at hloc
        exact Finset.mem_image.mpr ⟨_, Finset.mem_univ _, congrArg Sum.inl hloc⟩
      · have hzero : h.right e = 0 := not_not.mp (fun hne => ha ((h.mem_activeEdges _).mpr hne))
        have hne : (h.applyMove L R m).right e ≠ 0 := ((h.applyMove L R m).mem_activeEdges _).mp he
        have hv : rightEnd R m.vertex.2.1 e = m.vertex := by
          by_contra hn
          exact hne (by simp [applyMove, transferAt, hzero, hn])
        apply Finset.mem_union_right
        have hloc := rightAt_rightEnd R m.vertex.2.1 e
        rw [hv] at hloc
        exact Finset.mem_image.mpr ⟨_, Finset.mem_univ _, congrArg Sum.inr hloc⟩
  have hl : left.card ≤ Fintype.card A := Finset.card_image_le
  have hr : right.card ≤ Fintype.card B := Finset.card_image_le
  exact (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans
    (add_le_add le_rfl ((Finset.card_union_le _ _).trans (add_le_add hl hr))))

end LineWords

end

end QLDPCEncoding.Tanner
