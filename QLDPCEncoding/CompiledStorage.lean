import QLDPCEncoding.CompiledCounts
import QLDPCEncoding.WireBank

namespace QLDPCEncoding.AdditiveFFT

def Task.inputs (t : Task) : Bank :=
  ⟨⟨t.In⟩,WireOrder.active t.order t.cap⟩

def Task.outputs (t : Task) : Bank :=
  ⟨⟨t.Out⟩,WireOrder.masks t.order⟩

def CompiledTree.preBank : {t : Task} → CompiledTree t → Bank
  | _, .leaf _ => .empty
  | _, .split s cs =>
    let data := Bank.family s.visit fun i => (s.children i).inputs
    (data.append (.ofOrder s.temps)).append (Bank.family s.visit fun i => preBank (cs i))

def CompiledTree.postBank : {t : Task} → CompiledTree t → Bank
  | _, .leaf _ => .empty
  | t, .split s cs =>
    (Bank.family s.visit fun i => postBank (cs i)).append
      (t.outputs.append (.ofOrder s.extras))

end QLDPCEncoding.AdditiveFFT

namespace QLDPCEncoding.CleanAddition
noncomputable section

variable {I J U W : Type} [DecidableEq I] [DecidableEq J] [DecidableEq U] [DecidableEq W]
  {T : Bits I →ₗ[Bit] Bits J}

def onBank (A : CleanAddition T U) (e : U ≃ W) : CleanAddition T W where
  layers := CNOT.embedLayers ((Equiv.refl I).sumCongr ((Equiv.refl J).sumCongr e)).toEmbedding
    A.layers
  valid := CNOT.embedLayers_valid _ A.valid
  run x y := by
    rw [CNOT.flatten_embedLayers]
    let f := (Equiv.refl I).sumCongr ((Equiv.refl J).sumCongr e)
    let w := additionWord x y (0 : Bits W)
    have hw : w ∘ f = additionWord x y (0 : Bits U) := by
      funext i
      rcases i with i|j|u <;> rfl
    have h := CNOT.run_embed f.toEmbedding A.layers.flatten w
    change _ = CNOT.run A.layers.flatten (w ∘ f) at h
    rw [hw,A.run] at h
    funext p
    obtain ⟨p,rfl⟩ := f.surjective p
    exact (congrFun h p).trans (by rcases p with i|j|u <;> rfl)

end
end QLDPCEncoding.CleanAddition
