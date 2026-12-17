import QLDPCEncoding.TreePass
import QLDPCEncoding.PublishOrdered

namespace QLDPCEncoding.AdditiveFFT
variable {K : Type} {t : K → Task}

def outputOrder (o : VisitOrder K) (t : K → Task) : VisitOrder (FamilyOut t) :=
  o.join fun i => (t i).outputs.order.toVisitOrder

abbrev RawBatch (t : K → Task) (W : ∀ i, CompiledTree (t i)) :=
  Σ X : Type, List (List (CNOT (AdditionWires X (FamilyOut t)
    (Σ i, (W i).postBank.index.carrier))))

def publishReturn (o : VisitOrder K) (W : ∀ i, CompiledTree (t i))
    (p : ReturnPass (FamilyOut t) (Σ i, (W i).postBank.index.carrier)) : RawBatch t W :=
  ⟨p.1,p.2.publish (outputOrder o t)⟩

def batchLayers (o : VisitOrder K) (W : ∀ i, CompiledTree (t i)) (n : K → ℕ)
    (L depth : ℕ) : RawBatch t W :=
  publishReturn o W (parallelReturn o (fun i => (W i).returnPass L (n i)) depth)

end QLDPCEncoding.AdditiveFFT
