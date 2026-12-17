import QLDPCEncoding.Forward

namespace QLDPCEncoding

/-- The executable part of a forward computation, including the readout
needed to attach the next computation. -/
structure Pass (I J W : Type) where
  layers : List (List (CNOT (I ⊕ W)))
  output : J ↪ I ⊕ W

namespace Pass

variable {I J K W V : Type}

def skip (I : Type) : Pass I I Empty :=
  ⟨[],⟨Sum.inl,Sum.inl_injective⟩⟩

def start (ls : List (List (CNOT (AdditionWires I J W)))) : Pass I J (J ⊕ W) :=
  ⟨ls,⟨fun j => .inr (.inl j),by intro i j h; simpa using h⟩⟩

def link (p : Pass I J W) (q : Pass J K V) : Pass I K (W ⊕ V) :=
  ⟨CNOT.embedLayers Forward.first p.layers ++ CNOT.embedLayers (Forward.next p.output) q.layers,
    q.output.trans (Forward.next p.output)⟩

variable {R : Type} {X Y U : R → Type}

def parallel (o : VisitOrder R) (ps : ∀ i, Pass (X i) (Y i) (U i)) (n : ℕ) :
    Pass (Σ i, X i) (Σ i, Y i) (Σ i, U i) :=
  let e := (Forward.layout (X := X) (U := U)).toEmbedding
  let f : (Σ i, Y i) ↪ (Σ i, X i ⊕ U i) :=
    ⟨fun y => ⟨y.1,(ps y.1).output y.2⟩, by
      rintro ⟨i,y⟩ ⟨j,z⟩ he
      obtain ⟨rfl,hz⟩ := Sigma.mk.inj he
      exact congrArg (Sigma.mk i) ((ps i).output.injective (eq_of_heq hz))⟩
  let ls := (List.range n).map fun k => o.items.flatMap fun i =>
    (if h : k < (ps i).layers.length then (ps i).layers[k] else []).map
      (CNOT.embed (TableProgram.slot i))
  ⟨CNOT.embedLayers e ls,f.trans e⟩

end Pass

namespace Forward
variable {I J W : Type} [DecidableEq I] [DecidableEq W] {T : Bits I →ₗ[Bit] Bits J}

def image (p : Forward T W) : Pass I J W := ⟨p.prog.layers,p.output⟩

variable {R : Type} {X Y U : R → Type}
  [Fintype R] [DecidableEq R] [∀ i, DecidableEq (X i)] [∀ i, DecidableEq (U i)]
  {F : ∀ i, Bits (X i) →ₗ[Bit] Bits (Y i)}

theorem parallelImage (o : VisitOrder R) (P : ∀ i, Forward (F i) (U i)) (n : ℕ)
    (h : ∀ i, (P i).prog.depth ≤ n) :
    ∃ Q : Forward (CleanAddition.blockMap F) (Σ i, U i),
      Q.prog.depth = n ∧ Q.prog.gates = (∑ i, (P i).prog.gates) ∧
      Q.image = Pass.parallel o (fun i => (P i).image) n := by
  obtain ⟨Q,d,g,l,e⟩ := parallel o P n h
  refine ⟨Q,d,g,?_⟩
  unfold image
  rw [l]
  congr 1
  exact Function.Embedding.ext e

end Forward
end QLDPCEncoding
