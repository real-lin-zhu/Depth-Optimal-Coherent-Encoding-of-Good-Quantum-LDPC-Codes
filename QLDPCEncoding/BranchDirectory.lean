import QLDPCEncoding.TailDirectory
import QLDPCEncoding.FastKernel

namespace QLDPCEncoding.FastLine
open TailProjection AdditiveFFT WireOrder
variable {I : Type} [Fintype I] [DecidableEq I] (o : VisitOrder I)
    (a l h b : TailImage I) (j k : ℕ)

def visits (x : TailImage I) := x.1.order.visits
def slots (x : TailImage I) := x.1.order.size

theorem seed_visits :
    let y := seedRows o a l h j k
    visits y ≤ 10*(visits a+visits l+visits h)+
      128*(1+Fintype.card I+slots y) := by
  have hl : (WireOrder.labels o).size = Fintype.card I := (WireOrder.labels o).length
  have hv : (WireOrder.labels o).visits = 1+Fintype.card I := by
    rw [← hl]; simp [WireOrder.visits,WireOrder.labels,KeyBlock.raw,size]
  have he : WireOrder.empty.size = 0 := rfl
  have hw : WireOrder.empty.visits = 1 := rfl
  simp only [seedRows,correctionRows,dyadicRows,visits,slots,sumRows,thenRows,unitRows,
    Bank.append,Bank.ordered,Bank.empty,append_visits,append_size,hl,hv,he,hw]
  omega

theorem recursive_visits :
    let y := recursiveRows o a l h b k
    visits y ≤ 10*(visits a+visits l+visits h+visits b)+
      128*(1+Fintype.card I+slots y) := by
  have hl : (WireOrder.labels o).size = Fintype.card I := (WireOrder.labels o).length
  have hv : (WireOrder.labels o).visits = 1+Fintype.card I := by
    rw [← hl]; simp [WireOrder.visits,WireOrder.labels,KeyBlock.raw,size]
  have he : WireOrder.empty.size = 0 := rfl
  have hw : WireOrder.empty.visits = 1 := rfl
  simp only [recursiveRows,correctionRows,dyadicRows,visits,slots,sumRows,thenRows,unitRows,
    Bank.append,Bank.ordered,Bank.empty,append_visits,append_size,hl,hv,he,hw]
  omega

theorem seed_slots :
    slots l+slots h ≤ slots (seedRows o a l h j k) := by
  simp only [seedRows,correctionRows,dyadicRows,slots,sumRows,thenRows,unitRows,
    Bank.append,Bank.ordered,append_size]
  omega

theorem recursive_slots :
    slots l+slots h+slots b ≤ slots (recursiveRows o a l h b k) := by
  simp only [recursiveRows,correctionRows,dyadicRows,slots,sumRows,thenRows,unitRows,
    Bank.append,Bank.ordered,append_size]
  omega

omit [Fintype I] [DecidableEq I] in
theorem slots_eq (x : TailImage I) : slots x = Fintype.card x.1.carrier :=
  x.1.order.length

variable {K : Type} [Fintype K] [DecidableEq K]

theorem columns_visits (ko : VisitOrder K) :
    visits (columns ko b) ≤ visits b + 8*(1+Fintype.card K+slots (columns ko b)) := by
  have hl : (WireOrder.labels ko).size = Fintype.card K := (WireOrder.labels ko).length
  have hv : (WireOrder.labels ko).visits = 1+Fintype.card K := by
    rw [← hl]; simp [WireOrder.visits,WireOrder.labels,KeyBlock.raw,size]
  simp only [visits,slots,columns,Bank.ordered,pairs_visits,hl,hv]
  omega

end QLDPCEncoding.FastLine
