import QLDPCEncoding.TerminalSchedule
import QLDPCEncoding.PackedInterval
import QLDPCEncoding.LayerBlock

namespace QLDPCEncoding.AdditiveFFT
open Finset

def tagged (xs : List TaskCode) := xs.zipIdx.map Prod.swap

/-- Merge the cached tables. For each requested layer allow a full
table scan, including the two masks and the task index of every gate. -/
def traceWork (m : ℕ) (x : TaskCode) :=
  (generateLeaf x.dim x.cap).work +
    (2*m+2)*(2*x.dim+3+(3*m+6)*(leafTrace x).flatten.length)

def emitTerminal (m : ℕ) (xs : List TaskCode) : Counted (List (List NamedGate)) :=
  ⟨terminalSchedule m (tagged xs),2*m+2+(xs.map (traceWork m)).sum⟩

theorem traceLength (x : TaskCode) :
    (leafTrace x).flatten.length ≤ (2*x.dim+1)*2^x.dim := by
  have hl : (leafTrace x).flatten.length = (leafLayers x.dim x.cap).flatten.length := by
    rw [leafTrace,(generateLeaf_spec _ _).1,← List.map_flatten,List.length_map]
  have he : (leafAdder x.dim x.cap).layers.flatten.length =
      (leafLayers x.dim x.cap).flatten.length := CNOT.embedLayers_gateCount _ _
  have ha := Fintype.card_le_of_injective (fun a : Active (Fin x.dim) x.cap => a.val)
    Subtype.val_injective
  rw [Fintype.card_finset,Fintype.card_fin] at ha
  rw [hl,← he,add_mul,one_mul,mul_assoc]
  exact (leafCost (d := x.dim) x.cap).2.trans (Nat.add_le_add_left ha _)

theorem traceWork_le (m : ℕ) (x : TaskCode) (h : x.dim ≤ m) :
    traceWork m x ≤ 2^x.dim*(32*(m+2)^3) := by
  have ht := (traceLength x).trans (Nat.mul_le_mul_right _ (by omega : 2*x.dim+1 ≤ 2*m+1))
  have hs : 2*x.dim+3 ≤ (2*m+3)*2^x.dim :=
    (show 2*x.dim+3 ≤ 2*m+3 by omega).trans (Nat.le_mul_of_pos_right _ Nat.one_le_two_pow)
  have hw := (generateLeaf_spec x.dim x.cap).2.trans (Nat.mul_le_mul_left _
    (Nat.mul_le_mul_left 10 (Nat.pow_le_pow_left (by omega : x.dim+2 ≤ m+2) 2)))
  refine (Nat.add_le_add hw (Nat.mul_le_mul_left (2*m+2) (Nat.add_le_add hs
    (Nat.mul_le_mul_left (3*m+6) ht)))).trans ?_
  calc
    _ = 2^x.dim*(10*(m+2)^2+(2*m+2)*(2*m+3+(3*m+6)*(2*m+1))) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ (by nlinarith [Nat.zero_le (m^3),Nat.zero_le (m^2)])

namespace EvalTree
variable {K : Type} [DecidableEq K] (o : VisitOrder K) (t : K → Task)

def codeOf (t : K → Task) (i : K) := taskCode (t i) false

theorem orderIndex : Function.Injective (fun i => o.items.idxOf i) := by
  intro i j e
  have hi := List.getElem_idxOf (List.idxOf_lt_length_iff.mpr (o.all i))
  have hj := List.getElem_idxOf (List.idxOf_lt_length_iff.mpr (o.all j))
  exact hi.symm.trans ((by congr 1 : o.items[o.items.idxOf i]'(List.idxOf_lt_length_iff.mpr (o.all i)) = o.items[o.items.idxOf j]'(List.idxOf_lt_length_iff.mpr (o.all j))).trans hj)

theorem tagged_eq :
    tagged (o.items.map (codeOf t)) =
      o.items.map (fun i => (o.items.idxOf i,taskCode (t i) false)) := by
  apply List.ext_getElem
  · simp [tagged]
  intro i hi hi'
  simp only [tagged,List.getElem_map,List.getElem_zipIdx,Prod.swap,Nat.zero_add]
  have hl : i < o.items.length := by simpa using hi'
  exact Prod.ext (List.get_idxOf o.unique ⟨i,hl⟩).symm rfl

theorem emitTerminal_work [Fintype K] (m : ℕ) (ht : ∀ i, (t i).dim ≤ m) :
    (emitTerminal m (o.items.map (codeOf t))).work ≤ 2*m+2+
      (∑ i, (t i).volume)*(32*(m+2)^3) := by
  rw [emitTerminal,List.map_map,← rowSum o.unique,visitAll,sum_mul]
  exact Nat.add_le_add_left (sum_le_sum fun i _ => traceWork_le m _ (ht i)) _

end EvalTree
end QLDPCEncoding.AdditiveFFT
