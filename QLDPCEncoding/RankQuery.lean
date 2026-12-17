import QLDPCEncoding.LabelQuery
import QLDPCEncoding.TailSolver

namespace QLDPCEncoding.AdditiveFFT.LabelQuery
variable {K L X : Type} [DecidableEq K] [DecidableEq L]
    {o : VisitOrder K} {p : VisitOrder L} {x : WireOrder X}

def rename (u : LabelQuery p x) (e : K ≃ L) (hp : p.items = o.items.map e) :
    LabelQuery o x where
  name i := e.symm (u.name i)
  base := u.base
  stride := u.stride
  correct i := by
    have he : Ordinals o o.items.length (WireOrder.labels o).code :=
      (WireOrder.labels o).scan_keys.symm
    rw [← (he.transport e hp).code (u.name i)]
    exact u.correct i

end QLDPCEncoding.AdditiveFFT.LabelQuery

namespace QLDPCEncoding.TailProjection
open AdditiveFFT TailEvaluation
variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    (E : Finset (Finset I)) (o : VisitOrder E) (jo : Fin (Fintype.card J) ≃ J) (p : ℕ)

def rankQuery : LabelQuery o (rankOrder E o jo p) :=
  let r := WireOrder.numbered (channelOrder jo I)
  let w := LabelQuery.row o r
  let z := w.append (LabelQuery.void o r)
  let b := LabelQuery.block o (binaryOrder r p)
  ((w.append (LabelQuery.empty o)).append z).append ((w.append b).append z)

def highQuery : LabelQuery o (highOrder E o jo p) :=
  let u := dualOrder E o
  let w := LabelQuery.row u (WireOrder.numbered jo)
  let a := w.append (w.append (rankQuery _ u jo p))
  a.rename (flip E).symm rfl

variable {m k : ℕ} (order : Fin m ≃ I) (x : J → J → Bits (Finset I))
    {d : ℕ} (hp : channels J I ≤ 2^d) (plan : TailPlan E k)

def middleOrder :=
  let w := (WireOrder.numbered jo).pairs (WireOrder.labels (supportOrder order E))
  w.append (w.append (middleLayers E order jo x hp plan).1.order)

def middleQuery : LabelQuery (supportOrder order E) (middleOrder E jo order x hp plan) :=
  let w := LabelQuery.row (supportOrder order E) (WireOrder.numbered jo)
  match plan with
  | .low _ _ => w.append (w.append (rankQuery E _ jo d))
  | .high _ _ => w.append (w.append (highQuery E _ jo d))

end QLDPCEncoding.TailProjection
