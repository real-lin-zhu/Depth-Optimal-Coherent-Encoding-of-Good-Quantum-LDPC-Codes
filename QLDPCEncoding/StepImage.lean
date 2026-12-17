import QLDPCEncoding.LevelLinks

namespace QLDPCEncoding.AdditiveFFT

structure StepImage (I J S : Type) where
  memory : Bank
  layers : List (List (CNOT ((I ⊕ memory.index.carrier) ⊕ S)))
  output : J ↪ I ⊕ memory.index.carrier

namespace StepImage
variable {I J K A B S : Type}

def relabel (p : StepImage I J S) (x : I ≃ A) (y : J ≃ B) : StepImage A B S :=
  let e := Function.Embedding.sumMap x.toEmbedding (Function.Embedding.refl p.memory.index.carrier)
  ⟨p.memory,CNOT.embedLayers (Function.Embedding.sumMap e (Function.Embedding.refl S)) p.layers,
    (y.symm.toEmbedding.trans p.output).trans e⟩

def prepend (w : Bank) (p : Pass I J w.index.carrier) (q : StepImage J K S) : StepImage I K S :=
  let e := Forward.next (V := q.memory.index.carrier) p.output
  let first := CNOT.embedLayers (Forward.first (V := q.memory.index.carrier)) p.layers
  ⟨w.append q.memory,
    CNOT.embedLayers ⟨Sum.inl,Sum.inl_injective⟩ first ++
      (CNOT.embedLayers (Function.Embedding.sumMap e (Function.Embedding.refl S)) q.layers ++ []),
    q.output.trans e⟩

def extend (p : StepImage I J S) (v : Bank)
    (ls : List (List (CNOT (AdditionWires J v.index.carrier S)))) :
    StepImage I v.index.carrier S :=
  let e := Function.Embedding.sumMap (Forward.first (V := v.index.carrier) (I := I)
    (W := p.memory.index.carrier)) (Function.Embedding.refl S)
  let f := TableStep.layout (Forward.next (V := v.index.carrier) p.output)
    (Function.Embedding.refl S)
  ⟨p.memory.append v,CNOT.embedLayers e p.layers ++ (CNOT.embedLayers f ls ++ []),
    ⟨fun k => .inr (.inr k),fun _ _ h => Sum.inr.inj (Sum.inr.inj h)⟩⟩

def ofShared [DecidableEq I] [DecidableEq S] {T : Bits I →ₗ[Bit] Bits J}
    (w : Bank) (p : Shared T w.index.carrier S) : StepImage I J S :=
  ⟨w,p.step.program.layers,p.output⟩

end StepImage

variable {K : Type} [Fintype K] [DecidableEq K] {t : K → Task} {q : ℕ}

abbrev ForestImage (t : K → Task) (q : ℕ) :=
  StepImage (FamilyIn t) (FamilyOut t) (Fin (3*q))

def LevelCode.attach (o : VisitOrder K) (c : LevelCode t q) (h : c.Linked)
    (p : ForestImage c.next.task q) : ForestImage t q :=
  let down : Pass (FamilyIn t) c.next.inputs c.memory.index.carrier := h.1 ▸ c.prepare.2
  let up : List (List (CNOT (AdditionWires c.next.outputs (FamilyOut t) (Fin (3*q))))) :=
    h.2 ▸ c.restore.2
  let v := Bank.family o fun i => (t i).outputs
  let mid := p.relabel c.next.src c.next.dst
  (StepImage.prepend c.memory down mid).extend v up

end QLDPCEncoding.AdditiveFFT
