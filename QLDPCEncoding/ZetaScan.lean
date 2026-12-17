import QLDPCEncoding.OrderedSitesRank

namespace QLDPCEncoding.TailEvaluation
open AdditiveFFT

variable {I : Type} [DecidableEq I] {E : Finset (Finset I)}
    (h : ClosedBelow E) (v : VisitOrder I) (o : VisitOrder E)

/-- Scan every candidate, including those that are not targets. Charge two
passes over the mask for membership and deletion, then build the pair. -/
def scanStage (m : ℕ) (i : I) : Counted (List (CNOT E)) :=
  let ys := topRows o i
  ⟨localCopy (pairAt E h i) ys,1+o.items.length*(2*m+3)+ys.length*4⟩

theorem scanStage_le (m : ℕ) (i : I) :
    (scanStage h o m i).work ≤ 1+o.items.length*(2*m+7) := by
  have hh : (topRows o i).length ≤ o.items.length := List.length_filterMap_le _ _
  simp only [scanStage]
  nlinarith only [hh]

/-- Materialize the ordered transform once and reuse it in reverse.
The output charge counts reversal, embedding, concatenation and copying. -/
def scanZeta : Counted (List (List (CNOT (AdditionWires E E Empty)))) :=
  let z := Counted.scan v.items.reverse (scanStage h o v.items.length)
  let rows := CNOT.embedLayers (CleanAddition.outputOnly (I := ↥E) (W := Empty))
      (CNOT.reverseLayers z.value) ++ copyRows o ++
    CNOT.embedLayers CleanAddition.outputOnly z.value
  ⟨rows,z.work+8*(1+rows.length+rows.flatten.length)⟩

theorem scanZeta_eq : (scanZeta h v o).value = zetaRows h v o := by
  simp only [scanZeta,Counted.scan_value]
  rfl

variable [Fintype I]

def zetaBudget (m n : ℕ) :=
  m*(1+n*(2*m+7))+8*(1+(1+2*m)+(n+2*(m*n)))

theorem scanZeta_work :
    (scanZeta h v o).work ≤ zetaBudget (Fintype.card I) E.card := by
  have hv := (WireOrder.labels v).length
  have ho := (WireOrder.labels o).length
  change v.items.length = _ at hv
  change o.items.length = _ at ho
  rw [Fintype.card_coe] at ho
  have hscan := Counted.scan_work_le v.items.reverse (scanStage h o v.items.length)
    (1+o.items.length*(2*v.items.length+7)) (fun i _ => scanStage_le h o _ i)
  rw [List.length_reverse,ho,hv] at hscan
  obtain ⟨a,ha,hb,he⟩ := zetaRows_spec h v o
  rw [he,← scanZeta_eq] at ha hb
  change (Counted.scan v.items.reverse (scanStage h o v.items.length)).work +
    8*(1+(scanZeta h v o).value.length+(scanZeta h v o).value.flatten.length) ≤ _
  rw [ha,hv]
  unfold zetaBudget
  exact Nat.add_le_add hscan (Nat.mul_le_mul_left _ (Nat.add_le_add_left hb _))

end QLDPCEncoding.TailEvaluation
