import QLDPCEncoding.ConcurrentTables
import QLDPCEncoding.OrderedFamily

namespace QLDPCEncoding
noncomputable section

/-- Only the designated readout is specified. All other wires may
hold intermediate values until the enclosing computation is reversed. -/
structure Forward {I J : Type} [DecidableEq I] (T : Bits I →ₗ[Bit] Bits J)
    (W : Type) [DecidableEq W] where
  prog : TableProgram (I ⊕ W)
  output : J ↪ I ⊕ W
  correct : ∀ x, prog.run (Sum.elim x 0) ∘ output = T x

namespace Forward
variable {I J K W V : Type} [DecidableEq I] [DecidableEq J] [DecidableEq W]
  [DecidableEq V] {T : Bits I →ₗ[Bit] Bits J} {S : Bits J →ₗ[Bit] Bits K}

def start (A : CleanAddition T W) : Forward T (J ⊕ W) where
  prog := TableProgram.stage A
  output := ⟨fun j => .inr (.inl j), by intro i j h; simpa using h⟩
  correct x := by
    have h : Sum.elim x (0 : Bits (J ⊕ W)) = additionWord x 0 0 := by
      funext i; rcases i with i|j|w <;> rfl
    rw [h]
    funext j
    have hj := A.run x 0
    rw [zero_add] at hj
    exact congrFun hj (.inr (.inl j))

def first : I ⊕ W ↪ I ⊕ W ⊕ V :=
  ⟨Sum.elim Sum.inl (fun w => .inr (.inl w)),
    by rintro (i|w) (j|u) h <;> simp at h <;> simp [h]⟩

def next (e : J ↪ I ⊕ W) : J ⊕ V ↪ I ⊕ W ⊕ V where
  toFun := Sum.elim (e.trans first) (fun v => .inr (.inr v))
  inj' := by
    rintro (i|w) (j|u) h
    · exact congrArg Sum.inl (e.injective (first.injective h))
    · simp [first] at h; cases he : e i <;> rw [he] at h <;> cases h
    · simp [first] at h; cases he : e j <;> rw [he] at h <;> cases h
    · simpa using h

def link (P : Forward T W) (Q : Forward S V) : Forward (S.comp T) (W ⊕ V) where
  prog := (P.prog.place first).seq (Q.prog.place (next P.output))
  output := Q.output.trans (next P.output)
  correct x := by
    let v := Sum.elim x (0 : Bits (W ⊕ V))
    have hx : v ∘ first = Sum.elim x (0 : Bits W) := by
      funext a; cases a <;> rfl
    have h : (P.prog.place first).run v ∘ next P.output =
        Sum.elim (T x) (0 : Bits V) := by
      funext a
      cases a with
      | inl j =>
        have he := TableProgram.placeRun first P.prog v
        rw [hx] at he
        exact (congrFun he (P.output j)).trans (congrFun (P.correct x) j)
      | inr w =>
        apply TableProgram.placeOff
        rintro ⟨i|u,hi⟩ <;> cases hi
    rw [TableProgram.seqRun]
    funext k
    have he := TableProgram.placeRun (next P.output) Q.prog ((P.prog.place first).run v)
    rw [h] at he
    exact (congrFun he (Q.output k)).trans (congrFun (Q.correct (T x)) k)

@[simp] theorem linkCost (P : Forward T W) (Q : Forward S V) :
    (P.link Q).prog.gates = P.prog.gates + Q.prog.gates ∧
    (P.link Q).prog.depth = P.prog.depth + Q.prog.depth := by simp [link]

theorem clean [Fintype J] (P : Forward T W) :
    ∃ A : CleanAddition T W, A.layers.flatten.length = 2*P.prog.gates + Fintype.card J ∧
      A.layers.length = 2*P.prog.depth + 1 :=
  TableProgram.clean _ _ _ P.correct

section
variable {R : Type} {X Y U : R → Type}
def layout : (Σ i, X i ⊕ U i) ≃ (Σ i, X i) ⊕ (Σ i, U i) where
  toFun p := Sum.elim (fun x => .inl ⟨p.1,x⟩) (fun u => .inr ⟨p.1,u⟩) p.2
  invFun := Sum.elim (fun x => ⟨x.1,.inl x.2⟩) (fun u => ⟨u.1,.inr u.2⟩)
  left_inv := by rintro ⟨k,x|u⟩ <;> rfl
  right_inv := by rintro (i|j) <;> rfl

variable [Fintype R] [DecidableEq R] [∀ i, DecidableEq (X i)]
  [∀ i, DecidableEq (U i)] {F : ∀ i, Bits (X i) →ₗ[Bit] Bits (Y i)}

theorem parallel (o : VisitOrder R) (P : ∀ i, Forward (F i) (U i)) (n : ℕ)
    (h : ∀ i, (P i).prog.depth ≤ n) :
    ∃ Q : Forward (CleanAddition.blockMap F) (Σ i, U i),
      Q.prog.depth = n ∧ Q.prog.gates = (∑ i, (P i).prog.gates) ∧
      Q.prog.layers = CNOT.embedLayers (layout (X := X) (U := U)).toEmbedding
        ((List.range n).map (TableProgram.merge (fun i => (P i).prog) o.items)) ∧
      ∀ y, Q.output y = layout (X := X) (U := U) ⟨y.1,(P y.1).output y.2⟩ := by
  let C := TableProgram.inOrder (fun i => (P i).prog) o.items o.unique n
  let e := (layout (X := X) (U := U)).toEmbedding
  let f : (Σ i, Y i) ↪ (Σ i, X i ⊕ U i) :=
    ⟨fun y => ⟨y.1,(P y.1).output y.2⟩, by
      rintro ⟨i,y⟩ ⟨j,z⟩ he
      obtain ⟨rfl,hz⟩ := Sigma.mk.inj he
      exact congrArg (Sigma.mk i) ((P i).output.injective (eq_of_heq hz))⟩
  refine ⟨⟨C.place e,f.trans e,?_⟩, (TableProgram.placeDepth _ _).trans
    (TableProgram.inOrderDepth _ _ _ _), (TableProgram.placeGates _ _).trans
    (TableProgram.inOrderGates _ _ o.unique o.all _ h),rfl,fun _ => rfl⟩
  intro x
  let v := Sum.elim x (0 : Bits (Σ i, U i))
  funext y
  obtain ⟨i,y⟩ := y
  have hi := TableProgram.inOrderRun (fun i => (P i).prog) o.items o.unique o.all n h (v ∘ e) i
  have hv : (v ∘ e) ∘ TableProgram.slot i =
      Sum.elim (fun a => x ⟨i,a⟩) (0 : Bits (U i)) := by
    funext a; cases a <;> rfl
  rw [hv] at hi
  exact (congrFun (TableProgram.placeRun e C v) (f ⟨i,y⟩)).trans
    ((congrFun hi ((P i).output y)).trans (congrFun ((P i).correct _) y))
end

end Forward
end
end QLDPCEncoding
