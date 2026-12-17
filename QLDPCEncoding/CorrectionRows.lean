import QLDPCEncoding.TailSolver

namespace QLDPCEncoding.FastLine
open TailProjection AdditiveFFT

variable {I : Type}

def extendBank {W V : Type} (e : W ↪ V) :
    AdditionWires I I W ↪ AdditionWires I I V where
  toFun := Sum.elim (Sum.inl ∘ Function.Embedding.refl I)
    (Sum.elim (fun j => .inr (.inl j)) (fun u => .inr (.inr (e u))))
  inj' := by
    rintro (i|j|u) (a|b|c) h <;> simp at h <;> simp [h]

def sumRows (a b : TailImage I) : TailImage I :=
  let u : a.1.carrier ↪ a.1.carrier ⊕ b.1.carrier := ⟨Sum.inl,Sum.inl_injective⟩
  let v : b.1.carrier ↪ a.1.carrier ⊕ b.1.carrier := ⟨Sum.inr,Sum.inr_injective⟩
  ⟨a.1.append b.1,CNOT.embedLayers (extendBank u) a.2 ++
    CNOT.embedLayers (extendBank v) b.2⟩

variable [Fintype I] [DecidableEq I]

def thenRows (o : VisitOrder I) (a b : TailImage I) : TailImage I :=
  ⟨Bank.ordered ((WireOrder.labels o).append (a.1.order.append b.1.order)),CleanAddition.composeLayers a.2 b.2⟩

def unitRows (o : VisitOrder I) : TailImage I := ⟨.empty,copyRows o⟩

def Issued (a : TailImage I) (T : Endomorphism I) (c : Cost) : Prop :=
  ∃ A : CleanAddition T a.1.carrier, a.2 = A.layers ∧
    A.layers.flatten.length ≤ c.gates ∧ A.layers.length ≤ c.depth ∧
    Fintype.card a.1.carrier ≤ c.work

variable {T S : Endomorphism I} {a b : TailImage I} {u v : Cost}

omit [Fintype I] in
theorem Issued.implements (ha : Issued a T u) : Implements T u := by
  obtain ⟨A,_,hg,hd,hw⟩ := ha
  exact ⟨a.1.carrier,_,_,A,hg,hd,hw⟩

omit [Fintype I] in
theorem Issued.plus (ha : Issued a T u) (hb : Issued b S v) :
    Issued (sumRows a b) (T+S) (u.plus v) := by
  obtain ⟨A,hl,hg,hd,hw⟩ := ha
  obtain ⟨B,hl',hg',hd',hw'⟩ := hb
  let e : a.1.carrier ↪ a.1.carrier ⊕ b.1.carrier := ⟨Sum.inl, Sum.inl_injective⟩
  let f : b.1.carrier ↪ a.1.carrier ⊕ b.1.carrier := ⟨Sum.inr, Sum.inr_injective⟩
  let idI := Function.Embedding.refl I
  let X : CleanAddition T (a.1.carrier ⊕ b.1.carrier) := A.onSubregisters idI e
  let Y : CleanAddition S (a.1.carrier ⊕ b.1.carrier) := B.onSubregisters idI f
  refine ⟨X.add Y,?_,?_,?_,?_⟩
  · simp only [sumRows,hl,hl']; rfl
  · apply (X.add_resources Y).1.le.trans
    exact Nat.add_le_add ((A.onSubregisters_resources idI e).1.le.trans hg)
      ((B.onSubregisters_resources idI f).1.le.trans hg')
  · apply (X.add_resources Y).2.le.trans
    exact Nat.add_le_add ((A.onSubregisters_resources idI e).2.le.trans hd)
      ((B.onSubregisters_resources idI f).2.le.trans hd')
  · change Fintype.card (a.1.carrier ⊕ b.1.carrier) ≤ _
    rw [Fintype.card_sum]; exact Nat.add_le_add hw hw'

theorem Issued.thenDo (ha : Issued a T u) (hb : Issued b S v) (o : VisitOrder I) :
    Issued (thenRows o a b) (S*T) (u.thenDo v (Fintype.card I)) := by
  obtain ⟨A,hl,hg,hd,hw⟩ := ha
  obtain ⟨B,hl',hg',hd',hw'⟩ := hb
  refine ⟨A.compose B,?_,?_,?_,?_⟩
  · simp only [thenRows,hl,hl']; rfl
  · apply (A.compose_resources B).1.le.trans; exact Nat.add_le_add (Nat.mul_le_mul_left 2 hg) hg'
  · apply (A.compose_resources B).2.le.trans; exact Nat.add_le_add (Nat.mul_le_mul_left 2 hd) hd'
  · change Fintype.card (I ⊕ a.1.carrier ⊕ b.1.carrier) ≤ _
    rw [Fintype.card_sum,Fintype.card_sum]
    exact Nat.add_le_add_left (Nat.add_le_add hw hw') _

theorem issuedUnit (o : VisitOrder I) : Issued (unitRows o) 1 (copyCost (Fintype.card I)) := by
  obtain ⟨A,d,g,h⟩ := copyLeaf o
  exact ⟨A,h.symm,g.le,d.le,(Fintype.card_empty).le⟩

end QLDPCEncoding.FastLine
