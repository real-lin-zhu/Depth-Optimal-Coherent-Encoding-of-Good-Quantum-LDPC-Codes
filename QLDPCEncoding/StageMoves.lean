import QLDPCEncoding.TailEndpoints

namespace QLDPCEncoding.TailProjection.StageMoves
open AdditiveFFT TailEvaluation
variable {I J K W U V X Y Z A B : Type}

abbrev Layers (W : Type) := List (List (CNOT W))

/-- One header per layer and the two operand references of each CNOT. -/
def slots (ls : Layers W) := ls.length + 2*ls.flatten.length

/-- Each placement reads and writes a stream. The first input is used
twice. Two further sweeps cover concatenation of the three layer lists. -/
def compose (a : Counted (Layers (AdditionWires I J U)))
    (b : Counted (Layers (AdditionWires J K V))) :=
  (⟨CleanAddition.composeLayers a.value b.value,
    a.work+b.work+4*(2*slots a.value+slots b.value)⟩ :
    Counted (Layers (AdditionWires I K (J ⊕ (U ⊕ V)))))

theorem compose_slots (a : Counted (Layers (AdditionWires I J U)))
    (b : Counted (Layers (AdditionWires J K V))) :
    slots (compose a b).value = 2*slots a.value+slots b.value := by
  simp only [compose,slots,CleanAddition.composeLayers,List.length_append,List.flatten_append,
    CNOT.embedLayers_depth,CNOT.embedLayers_gateCount]
  omega

theorem compose_work {n : ℕ} (a : Counted (Layers (AdditionWires I J U)))
    (b : Counted (Layers (AdditionWires J K V)))
    (ha : a.work ≤ n*slots a.value) (hb : b.work ≤ n*slots b.value) :
    (compose a b).work ≤ (n+4)*slots (compose a b).value := by
  rw [compose_slots,add_mul]
  exact Nat.add_le_add_right ((Nat.add_le_add ha hb).trans (by rw [← mul_add]; gcongr; omega)) _

/-- Charge channel iteration even when a layer has no gates. The three
maps are the fiber placement, distribution over the wire sums, and
the two external changes of coordinates. -/
def replicateOn (o : VisitOrder J) (a : J × X ≃ A) (b : J × Y ≃ B)
    (ls : Counted (Layers (AdditionWires X Y Z))) :=
  (⟨repeatRows o a b ls.value,ls.work + o.items.length*ls.value.length +
    6*(ls.value.length+2*(o.items.length*ls.value.flatten.length))⟩ :
    Counted (Layers (AdditionWires A B (J × Z))))

theorem repeat_work (o : VisitOrder J) (a : J × X ≃ A) (b : J × Y ≃ B)
    (ls : Counted (Layers (AdditionWires X Y Z))) {n : ℕ}
    (ho : 1 ≤ o.items.length) (hl : ls.work ≤ n*slots ls.value) :
    (replicateOn o a b ls).work ≤ (n+o.items.length+6)*slots (replicateOn o a b ls).value := by
  simp only [replicateOn,slots,repeatRows,CNOT.embedLayers_depth,CNOT.embedLayers_gateCount,
    CNOT.parallelOn_depth,CNOT.parallelOn_gateCount,add_mul]
  refine Nat.add_le_add_right (Nat.add_le_add (hl.trans ?_) ?_) _
  · unfold slots
    gcongr
    exact Nat.le_mul_of_pos_left _ ho
  · gcongr
    omega

/-- Transpose and exchange the operands, reverse the placed pass, create
the input and readout copies, then concatenate the two borrowed passes. -/
def transpose (i : VisitOrder I) (j : VisitOrder J) (ls : Layers (AdditionWires I J W)) :=
  (⟨BorrowedReadout.transposeRows i j ls,
    6*slots ls + 4*slots ls + 2*slots ls +
    2*(2+2*i.items.length+2*j.items.length) +
    6*(4*slots ls+4+4*i.items.length+4*j.items.length)⟩ :
    Counted (Layers (AdditionWires J I (BorrowedReadout.Bank J I W))))

theorem transpose_slots (i : VisitOrder I) (j : VisitOrder J)
    (ls : Layers (AdditionWires I J W)) :
    slots (transpose i j ls).value = 4*slots ls+4+4*i.items.length+4*j.items.length := by
  simp only [transpose,slots,BorrowedReadout.transposeRows,BorrowedReadout.orderedCircuit,
    List.length_append,List.flatten_append,CNOT.embedLayers_depth,CNOT.embedLayers_gateCount,
    CNOT.transposeLayers_depth,CNOT.transposeLayers_gateCount,List.flatten_singleton,
    CNOT.flatten_reverseLayers,List.length_reverse,localCopy,List.length_map,List.length_cons,List.length_nil]
  simp only [CNOT.reverseLayers,List.length_map,List.length_reverse,CNOT.embedLayers_depth,
    CNOT.transposeLayers_depth]
  omega

theorem transpose_work (i : VisitOrder I) (j : VisitOrder J)
    (ls : Layers (AdditionWires I J W)) :
    (transpose i j ls).work ≤ 10*slots (transpose i j ls).value := by
  rw [transpose_slots]
  dsimp only [transpose]
  omega

end QLDPCEncoding.TailProjection.StageMoves
