import QLDPCEncoding.UpperCircuit

namespace QLDPCEncoding
namespace AdditiveFFT.Bank
abbrev carrier (b : Bank) := b.index.carrier

def ordered {X : Type} [Fintype X] [DecidableEq X] (o : WireOrder X) : Bank :=
  ⟨⟨X⟩,o⟩
end AdditiveFFT.Bank

namespace TailProjection
open AdditiveFFT TailEvaluation
set_option synthInstance.maxSize 8192

def binaryOrder {R : Type} (r : WireOrder R) (p : ℕ) :
    WireOrder (RowMap.Scratch R R (Fin p) (Fin p)) :=
  let w := r.pairs (WireOrder.masks (Equiv.refl (Fin p)))
  let v := r.pairs .empty
  w.append (v.append (w.append (.append .empty (w.append (r.append v)))))

variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    (E : Finset (Finset I)) (o : VisitOrder E) (jo : Fin (Fintype.card J) ≃ J) (p : ℕ)

def rankOrder : WireOrder (RankWork E (J × Rank I) p) :=
  let r := WireOrder.numbered (channelOrder jo I)
  let w := r.pairs (WireOrder.labels o)
  let z := w.append (r.pairs .empty)
  let b := WireOrder.family (WireOrder.labels o) (fun _ => binaryOrder r p)
  ((w.append .empty).append z).append ((w.append b).append z)

def highOrder : WireOrder (HighWork E J p) :=
  let u := dualOrder E o
  let w := (WireOrder.numbered jo).pairs (WireOrder.labels u)
  w.append (w.append (rankOrder _ u jo p))

def tailBank {m : ℕ} (v : Fin m ≃ I) (a b c : Bank) : Bank :=
  let j := WireOrder.numbered jo
  let w := WireOrder.labels o
  let x := j.pairs w
  let y := j.pairs ((WireOrder.masks v).append (w.append a.order))
  Bank.ordered (x.append (y.append (x.append (b.order.append (j.pairs c.order)))))

end TailProjection
end QLDPCEncoding
