import QLDPCEncoding.StepImage
import QLDPCEncoding.ForestCost

namespace QLDPCEncoding.AdditiveFFT

variable {K : Type} [Fintype K] [DecidableEq K] (t : K → Task) (o : VisitOrder K)

def terminalBank :=
  Bank.family o fun i => (t i).outputs.append Bank.empty

def terminalImage (m q : ℕ) : ForestImage t q :=
  let a := Pass.parallel o (fun i => terminalPass (t i)) (2*m+1)
  ⟨terminalBank t o,CNOT.embedLayers ⟨Sum.inl,Sum.inl_injective⟩ a.layers,a.output⟩

open EvalTree

theorem terminalImage_spec (m q : ℕ) (h : ∀ i, (t i).dim ≤ m) :
    ∃ p : Shared (familyValue t) (terminalBank t o).index.carrier (Fin (3*q)),
      terminalImage t o m q = StepImage.ofShared (terminalBank t o) p ∧
      Fintype.card (terminalBank t o).index.carrier = volume t ∧
      p.step.program.gates ≤ (2*m+1)*volume t ∧ p.step.program.depth = 2*m+1 ∧
      LayerBlock (emitTerminal m (o.items.map (codeOf t))).value 0 p.step.program.layers := by
  obtain ⟨P,w,g,d,he,ho,block⟩ := last o h q
  refine ⟨P,?_,w,g,d,block⟩
  dsimp only [terminalImage,StepImage.ofShared]
  exact congrArg₂ (StepImage.mk (terminalBank t o)) he.symm ho.symm

end QLDPCEncoding.AdditiveFFT
