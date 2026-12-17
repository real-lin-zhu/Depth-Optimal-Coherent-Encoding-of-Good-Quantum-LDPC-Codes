import QLDPCEncoding.RankCache
import QLDPCEncoding.RankEndpoints
import QLDPCEncoding.OptionalQuery

namespace QLDPCEncoding.TailProjection
open AdditiveFFT LabelQuery DegreeCorrection TailEvaluation
variable {I J G : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    (E : Finset (Finset I)) (jo : Fin (Fintype.card J) ≃ J)
    {m k : ℕ} (order : Fin m ≃ I)
    (plan : TailPlan E k)

def kernelOrder (e : Finset I ≃ G) : VisitOrder G :=
  let v := (WireOrder.masks order).toVisitOrder
  ⟨v.items.map e,v.unique.map e.injective,
    fun y => List.mem_map.mpr ⟨e.symm y,v.all _,e.apply_symm_apply y⟩⟩

variable [DecidableEq G] (e : Finset I ≃ G)

def kernelLabels := ((WireOrder.numbered jo).pairs (WireOrder.labels (kernelOrder order e))).toVisitOrder

theorem kernel_ordinals : Ordinals (kernelLabels jo order e) (Fintype.card J*2^m)
    (fun t => maskNumber order (e.symm t.2)+2^m*(jo.symm t.1).val) := by
  have hg : Ordinals (kernelOrder order e) (2^m) (fun g => maskNumber order (e.symm g)) :=
    (Ordinals.masks order).transport e rfl
  exact Ordinals.pairs (x := WireOrder.numbered jo)
    (y := WireOrder.labels (kernelOrder order e)) (Ordinals.numbered jo) hg

def inputQuery (o : VisitOrder E) :
    LabelQuery (padded o) (WireOrder.labels (kernelLabels jo order e)) where
  name _ := none
  base t := maskNumber order (e.symm t.2)+2^m*(jo.symm t.1).val
  stride _ := 0
  correct i := by rw [zero_mul,add_zero,(kernel_ordinals jo order e).code]

set_option synthInstance.maxSize 8192

def middleBankAt (xs : VisitOrder E) (jo : Fin (Fintype.card J) ≃ J)
    (d : ℕ) (plan : TailPlan E k) : Bank :=
  match plan with
  | .low _ _ => Bank.ordered (rankOrder E xs jo d)
  | .high _ _ => Bank.ordered (highOrder E xs jo d)

def middleBits (xs : VisitOrder E) (order : Fin m ≃ I) (jo : Fin (Fintype.card J) ≃ J)
    (x : RankData I J) {d : ℕ} (hp : channels J I ≤ 2^d) (plan : TailPlan E k) :
    List (List (CNOT (AdditionWires (J × E) (J × E) (middleBankAt E xs jo d plan).carrier))) :=
  match plan with
  | .low hc _ => productFrom E hc (cardOrder order) xs jo x hp
  | .high hc _ => highFrom E (cardOrder order) xs jo x hp hc

variable (xs : VisitOrder E)

def middleScratch (d : ℕ) :
    LabelQuery xs (middleBankAt E xs jo d plan).order :=
  match plan with
  | .low _ _ => rankQuery E _ jo d
  | .high _ _ => highQuery E _ jo d

def scratchQuery (d : ℕ) (a c : Bank) :
    LabelQuery (padded xs)
      (tailBank E xs jo order a
        (middleBankAt E xs jo d plan) c).order :=
  let o := xs
  let j := WireOrder.numbered jo
  let t := (row o j).pad
  let z := duplicate j ((direct o (WireOrder.masks order)).append
    ((ordinal o).pad.append (direct o a.order)))
  t.append (z.append (t.append ((middleScratch E jo plan xs d).pad.append
    (duplicate j (direct o c.order)))))

def endpointOrder (a : Bank) :=
  let r := WireOrder.labels (kernelLabels jo order e)
  r.append (r.append a.order)

def tailQuery (d : ℕ) (a c : Bank) :
    LabelQuery (padded xs)
      (endpointOrder jo order e (tailBank E xs jo order a
        (middleBankAt E xs jo d plan) c)) :=
  let r := inputQuery E jo order e xs
  r.append (r.append (scratchQuery E jo order plan xs d a c))

end QLDPCEncoding.TailProjection
