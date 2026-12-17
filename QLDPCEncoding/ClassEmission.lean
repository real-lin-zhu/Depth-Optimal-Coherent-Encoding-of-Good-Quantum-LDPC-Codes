import QLDPCEncoding.ClassLayers
import QLDPCEncoding.CutoffScan

namespace QLDPCEncoding.AdditiveFFT.ClassEmission
open FastLine TailEvaluation BorrowedReadout

variable {U R T W : Type} [Fintype U] [Fintype R] [DecidableEq U]
    (ord : RowOrders U R)

def copies {Y : Type} (xs : List Y) :=
  CNOT.embedLayers ((Equiv.refl Y).sumCongr (Equiv.sumEmpty Y Empty).symm).toEmbedding
    [localCopy (copyPlacement Y) xs]

def direct (r : ℕ) :=
  let small := Suffix.scanActive ord.vars r
  let all := maskScan (Fintype.card U)
  let ys := all.value.map ord.vars.finsetCongr
  let rows := sites ord.rows
  let pre := copies (small.value.flatMap fun i => rows.map (Sigma.mk (β := fun _ => R) i))
  let post := copies (rows.flatMap fun i => ys.map (Prod.mk i))
  (⟨(pre,post),small.work + all.work +
    16 * (ys.length+1) * (rows.length+1) * (Fintype.card U+1)^2⟩ : Counted _)

theorem direct_eq (r : ℕ) :
    (direct ord r).value = (copyRows (coefficientOrder ord r),copyRows (valueOrder ord)) := by
  simp only [direct,Suffix.scanActive_eq,maskScan_eq,copyRows,coefficientOrder,valueOrder,
    VisitOrder.join,List.map_flatMap,List.map_map,subsets,copies]
  rfl

variable (a : R → U)

def residual (ys : List (Finset U)) :=
  let xs := (sites ord.rows ×ˢ ys).filterMap fun p =>
    if h : a p.1 ∉ p.2 then some (⟨p,h⟩ : Residual a) else none
  let D := fun b => localCopy (duplicate a b) xs
  CNOT.embedLayers ((Equiv.refl (Residual a)).sumCongr
    (Equiv.sumEmpty (R × Finset U) Empty).symm).toEmbedding [D false,D true]

def acrossList (ys : List (Finset U))
    (kernel : List (List (CNOT (AdditionWires T R W)))) :=
  let Y := Finset U
  let f := (Equiv.prodSumDistrib Y T (R ⊕ W)).trans
    ((Equiv.refl _).sumCongr (Equiv.prodSumDistrib Y R W))
  let g := (Equiv.refl (Y × T)).sumCongr
    ((Equiv.prodComm Y R).sumCongr (Equiv.refl (Y × W)))
  CNOT.embedLayers g.toEmbedding
    (CNOT.embedLayers f.toEmbedding (CNOT.parallelOn ys kernel))

variable [Fintype T] (src : GroupImage R T W)

def reassemble (ys : List (Finset U)) :=
  let l : Finset U × T ↪ ChildTables a T := ⟨Sum.inl,Sum.inl_injective⟩
  let g : Residual a ↪ ChildTables a T := ⟨Sum.inr,Sum.inr_injective⟩
  let v : Empty ↪ Finset U × W := ⟨Empty.elim,by intro x; cases x⟩
  let e := Function.Embedding.sumMap l (Function.Embedding.refl ((R × Finset U) ⊕ Finset U × W))
  let f := Function.Embedding.sumMap g (Function.Embedding.sumMap
    (Function.Embedding.refl (R × Finset U)) v)
  CNOT.embedLayers e (acrossList ys src.kernel) ++
    CNOT.embedLayers f (residual ord a ys)

def emit :=
  let all := maskScan (Fintype.card U)
  let ys := all.value.map ord.vars.finsetCongr
  let ls := reassemble ord a src ys
  (⟨ls,all.work + 16*(ys.length+1)*((sites ord.rows).length+1)*(Fintype.card U+1)^2 +
    8*(ls.length+ls.flatten.length)⟩ : Counted _)

theorem emit_eq : (emit ord a src).value = rejoinRows ord a src := by
  simp only [emit,maskScan_eq]
  rfl

end QLDPCEncoding.AdditiveFFT.ClassEmission
