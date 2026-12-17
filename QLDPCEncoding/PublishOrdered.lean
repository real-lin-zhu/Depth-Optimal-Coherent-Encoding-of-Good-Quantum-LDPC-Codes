import QLDPCEncoding.ForwardPass
import QLDPCEncoding.OrderedSites

namespace QLDPCEncoding
open AdditiveFFT TableProgram

variable {I J W : Type}

def Pass.publish (p : Pass I J W) (o : VisitOrder J) :=
  CNOT.embedLayers bank p.layers ++ [localCopy (put p.output) o.items] ++
    CNOT.embedLayers bank (CNOT.reverseLayers p.layers)

variable [DecidableEq I] [DecidableEq J] [DecidableEq W] [Fintype J]
  {T : Bits I →ₗ[Bit] Bits J}

theorem Forward.publishOrdered (P : Forward T W) (o : VisitOrder J) :
    ∃ A : CleanAddition T W, A.layers.flatten.length = 2*P.prog.gates + Fintype.card J ∧
      A.layers.length = 2*P.prog.depth + 1 ∧ A.layers = P.image.publish o := by
  obtain ⟨hv,hl,h⟩ := localCopy_spec (put P.output) o.items ⟨o.unique,o.all⟩
  let C : TableProgram (AdditionWires I J W) :=
    ⟨[localCopy (put P.output) o.items],by
      intro l he
      obtain rfl := List.mem_singleton.mp he
      exact hv⟩
  let A := ((P.prog.place bank).seq C).seq (P.prog.undo.place bank)
  have hc (v : Bits (I ⊕ W)) (y : Bits J) :
      C.run (join v y) = join v (y + v ∘ P.output) := by
    change CNOT.run [localCopy (put P.output) o.items].flatten _ = _
    rw [List.flatten_singleton,h,putRun]
  refine ⟨⟨A.layers,A.valid,?_⟩,?_,?_,rfl⟩
  · intro x y
    change A.run (join (Sum.elim x 0) y) = _
    unfold A
    rw [seqRun,seqRun,onBank,hc,onBank,undoRun,P.correct]
    rfl
  · change A.gates = _
    simp only [A,seqGates,placeGates]
    simp only [gates,C,undo,CNOT.flatten_reverseLayers,List.length_reverse,
      List.flatten_singleton,hl]
    omega
  · change A.depth = _
    simp only [A,seqDepth,placeDepth]
    simp only [depth,C,undo,CNOT.reverseLayers,List.length_singleton,
      List.length_map,List.length_reverse]
    omega

end QLDPCEncoding
