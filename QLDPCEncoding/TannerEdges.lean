import QLDPCEncoding.LabelledLine

/-!
# Edges and vertices of the labelled face complex

The two vertex flags record whether the left and right addresses have
moved. Each left edge is based at the vertex with left flag `false`, and
each right edge at the vertex with right flag `false`. The other flag,
the edge label, and the base address identify an edge even when generators
are repeated or equal to the identity.
-/

namespace QLDPCEncoding.Tanner

abbrev Vertex (G : Type*) := Bool × Bool × G
abbrev LeftEdge (A G : Type*) := Bool × A × G
abbrev RightEdge (B G : Type*) := Bool × B × G
abbrev Edge (A B G : Type*) := LeftEdge A G ⊕ RightEdge B G

variable {A B G : Type*} [Group G]

def vertexColor (v : Vertex G) : Bool := v.1 ^^ v.2.1

def leftAt (L : PairedLabels A G) (v : Vertex G) (a : A) : LeftEdge A G :=
  (v.2.1, L.leftOrientation v.1 (a, v.2.2))

def rightAt (R : PairedLabels B G) (v : Vertex G) (b : B) : RightEdge B G :=
  (v.1, R.rightOrientation v.2.1 (b, v.2.2))

def leftEnd (L : PairedLabels A G) (i : Bool) (e : LeftEdge A G) : Vertex G :=
  (i, e.1, if i then L.generator e.2.1 * e.2.2 else e.2.2)

def rightEnd (R : PairedLabels B G) (j : Bool) (e : RightEdge B G) : Vertex G :=
  (e.1, j, if j then e.2.2 * R.generator e.2.1 else e.2.2)

def edgeEnd (L : PairedLabels A G) (R : PairedLabels B G) (i : Bool) : Edge A B G → Vertex G :=
  Sum.elim (leftEnd L i) (rightEnd R i)

theorem edgeEnd_vertexColor (L : PairedLabels A G) (R : PairedLabels B G) (e : Edge A B G) :
    vertexColor (edgeEnd L R true e) = !vertexColor (edgeEnd L R false e) := by
  rcases e with ⟨j, a, x⟩ | ⟨j, b, x⟩ <;> cases j <;> rfl

theorem leftEnd_leftAt (L : PairedLabels A G) (v : Vertex G) (a : A) : leftEnd L v.1 (leftAt L v a) = v := by
  rcases v with ⟨i, j, x⟩
  cases i <;> simp [leftEnd, leftAt, L.generator_inverse, ← mul_assoc]

theorem rightEnd_rightAt (R : PairedLabels B G) (v : Vertex G) (b : B) :
    rightEnd R v.2.1 (rightAt R v b) = v := by
  rcases v with ⟨i, j, x⟩
  cases j <;> simp [rightEnd, rightAt, R.generator_inverse, mul_assoc]

/-- The local left slots are exactly the two endpoints of each left edge. -/
def leftVertexSlots (L : PairedLabels A G) : Vertex G × A ≃ Bool × LeftEdge A G where
  toFun p := (p.1.1, leftAt L p.1 p.2)
  invFun p :=
    let a := (L.leftOrientation p.1).symm p.2.2
    ((p.1, p.2.1, a.2), a.1)
  left_inv := by
    rintro ⟨⟨i, j, x⟩, a⟩
    change ((i, j, ((L.leftOrientation i).symm (L.leftOrientation i (a, x))).2),
      ((L.leftOrientation i).symm (L.leftOrientation i (a, x))).1) = ((i, j, x), a)
    rw [Equiv.symm_apply_apply]
  right_inv := by
    rintro ⟨i, j, a, x⟩
    change (i, j, L.leftOrientation i ((L.leftOrientation i).symm (a, x))) = (i, j, a, x)
    rw [Equiv.apply_symm_apply]

/-- The local right slots are exactly the two endpoints of each right edge. -/
def rightVertexSlots (R : PairedLabels B G) : Vertex G × B ≃ Bool × RightEdge B G where
  toFun p := (p.1.2.1, rightAt R p.1 p.2)
  invFun p :=
    let b := (R.rightOrientation p.1).symm p.2.2
    ((p.2.1, p.1, b.2), b.1)
  left_inv := by
    rintro ⟨⟨i, j, x⟩, b⟩
    change ((i, j, ((R.rightOrientation j).symm (R.rightOrientation j (b, x))).2),
      ((R.rightOrientation j).symm (R.rightOrientation j (b, x))).1) = ((i, j, x), b)
    rw [Equiv.symm_apply_apply]
  right_inv := by
    rintro ⟨j, i, b, x⟩
    change (j, i, R.rightOrientation j ((R.rightOrientation j).symm (b, x))) = (j, i, b, x)
    rw [Equiv.apply_symm_apply]

def faceVertex (L : PairedLabels A G) (R : PairedLabels B G) (i j : Bool) (p : Face A B G) : Vertex G :=
  (i, j, (L.corner R i j p).2.2)

/-- Recover a physical face from its two local labels at a vertex. -/
def faceAt (L : PairedLabels A G) (R : PairedLabels B G) (v : Vertex G) (a : A) (b : B) : Face A B G :=
  L.corner R v.1 v.2.1 (a, b, v.2.2)

theorem faceVertex_faceAt (L : PairedLabels A G) (R : PairedLabels B G) (v : Vertex G) (a : A) (b : B) :
    faceVertex L R v.1 v.2.1 (faceAt L R v a b) = v := by
  rcases v with ⟨i, j, x⟩
  change (i, j, (L.corner R i j (L.corner R i j (a, b, x))).2.2) = (i, j, x)
  rw [L.corner_involutive R i j (a, b, x)]

def leftFaceEdge (R : PairedLabels B G) (p : Face A B G) (j : Bool) : LeftEdge A G :=
  (j, p.1, if j then p.2.2 * R.generator p.2.1 else p.2.2)

def rightFaceEdge (L : PairedLabels A G) (p : Face A B G) (i : Bool) : RightEdge B G :=
  (i, p.2.1, if i then L.generator p.1 * p.2.2 else p.2.2)

theorem leftEnd_leftFaceEdge (L : PairedLabels A G) (R : PairedLabels B G) (p : Face A B G) (i j : Bool) :
    leftEnd L i (leftFaceEdge R p j) = faceVertex L R i j p := by
  rcases p with ⟨a, b, x⟩
  cases i <;> cases j <;> simp [leftEnd, leftFaceEdge, faceVertex, PairedLabels.corner, mul_assoc]

theorem rightEnd_rightFaceEdge (L : PairedLabels A G) (R : PairedLabels B G) (p : Face A B G) (i j : Bool) :
    rightEnd R j (rightFaceEdge L p i) = faceVertex L R i j p := by
  rcases p with ⟨a, b, x⟩
  cases i <;> cases j <;> simp [rightEnd, rightFaceEdge, faceVertex, PairedLabels.corner, mul_assoc]

def leftNeighbor (L : PairedLabels A G) (v : Vertex G) (a : A) : Vertex G :=
  (!v.1, v.2.1, L.generator a * v.2.2)

def rightNeighbor (R : PairedLabels B G) (v : Vertex G) (b : B) : Vertex G :=
  (v.1, !v.2.1, v.2.2 * R.generator b)

theorem leftFaceEdge_faceAt (L : PairedLabels A G) (R : PairedLabels B G) (v : Vertex G) (a : A) (b : B) :
    leftFaceEdge R (faceAt L R v a b) v.2.1 = leftAt L v a := by
  rcases v with ⟨i, j, x⟩
  cases i <;> cases j <;>
    simp [leftFaceEdge, faceAt, PairedLabels.corner, leftAt, R.generator_inverse, mul_assoc]

theorem rightFaceEdge_faceAt (L : PairedLabels A G) (R : PairedLabels B G) (v : Vertex G) (a : A) (b : B) :
    rightFaceEdge L (faceAt L R v a b) v.1 = rightAt R v b := by
  rcases v with ⟨i, j, x⟩
  cases i <;> cases j <;>
    simp [rightFaceEdge, faceAt, PairedLabels.corner, rightAt, L.generator_inverse, ← mul_assoc]

theorem leftFaceEdge_faceAt_opposite (L : PairedLabels A G) (R : PairedLabels B G)
    (v : Vertex G) (a : A) (b : B) :
    leftFaceEdge R (faceAt L R v a b) (!v.2.1) = leftAt L (rightNeighbor R v b) a := by
  rcases v with ⟨i, j, x⟩
  cases i <;> cases j <;>
    simp [leftFaceEdge, faceAt, PairedLabels.corner, leftAt, rightNeighbor, mul_assoc]

theorem rightFaceEdge_faceAt_opposite (L : PairedLabels A G) (R : PairedLabels B G)
    (v : Vertex G) (a : A) (b : B) :
    rightFaceEdge L (faceAt L R v a b) (!v.1) = rightAt R (leftNeighbor L v a) b := by
  rcases v with ⟨i, j, x⟩
  cases i <;> cases j <;>
    simp [rightFaceEdge, faceAt, PairedLabels.corner, rightAt, leftNeighbor, mul_assoc]

end QLDPCEncoding.Tanner
