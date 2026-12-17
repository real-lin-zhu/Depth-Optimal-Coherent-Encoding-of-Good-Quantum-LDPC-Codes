import QLDPCEncoding.ScannedCell

namespace QLDPCEncoding.AddressLevel.Meter
open AddressOps.Edge BinaryAddress BinaryKernelElimination TailEvaluation GroupEnumeration
open CayleyEdgeCoordinates
variable {I : Type} {B : AddressLevel I} {h a : ℕ} (M : Meter B)
    (G : GroupEnumeration B h) (u : Fin a ≃ I) (T : State (a*B.n))

def scannedRow (w : ℕ) (x : B.X) (v y : Bits (Fin T.size)) (i : Fin T.size) :
    Counted Bit := do
  let terms ← Counted.scan (List.finRange T.size) fun j => do
    let b ← M.scannedCell G u T w x i j
    (⟨b*y j,5+2*w+4⟩ : Counted Bit)
  (⟨v i+terms.sum,2+w+2⟩ : Counted Bit)

def rowCost (h n d w b : ℕ) := d*(cellBudget h n d w b + (5+2*w+4)) + (2+w+2)

theorem scannedRow_spec (w : ℕ) (hw : a*B.n ≤ 2^w) (hd : T.size ≤ 2^w)
    (x : B.X) (v y : Bits (Fin T.size)) (i : Fin T.size) :
    let t := M.scannedRow G u T w x v y i
    t.value = (multiplyAdd (action B.ops (B.edgeIndices u) T x) v y).value[i] ∧
      t.work ≤ rowCost h (a*B.n) T.size w M.bound := by
  have ht := M.scannedCell_spec G u T w hw hd x i
  constructor
  · simp only [scannedRow,Counted.bind_value,Counted.scan_value,(ht _).1,cell,
      (M.mul_spec _ _).1,multiplyAdd]
    simp
    rfl
  · rw [scannedRow,Counted.bind_work]
    apply Nat.add_le_add_right
    apply (Counted.scan_work_le _ _ (cellBudget h (a*B.n) T.size w M.bound + (5+2*w+4)) ?_).trans_eq
      (by rw [List.length_finRange])
    intro j _
    rw [Counted.bind_work]
    exact Nat.add_le_add_right (ht j).2 _

def scannedAction (w : ℕ) (x : B.X) (v y : Bits (Fin T.size)) : Counted (Bits (Fin T.size)) :=
  let rows := Vector.ofFn (M.scannedRow G u T w x v y)
  ⟨fun i => rows[i.val].value,(rows.toList.map Counted.work).sum⟩

theorem scannedAction_spec (w : ℕ) (hw : a*B.n ≤ 2^w) (hd : T.size ≤ 2^w)
    (x : B.X) (v y : Bits (Fin T.size)) :
    let t := M.scannedAction G u T w x v y
    t.value = (fun i => (multiplyAdd (action B.ops (B.edgeIndices u) T x) v y).value[i]) ∧
      t.work ≤ T.size*rowCost h (a*B.n) T.size w M.bound := by
  have ht := M.scannedRow_spec G u T w hw hd x v y
  constructor
  · funext i
    simpa only [scannedAction,Vector.getElem_ofFn] using (ht i).1
  · simp only [scannedAction,Vector.toList_ofFn,List.ofFn_eq_map,List.map_map,Function.comp_def]
    rw [← Counted.scan_work]
    exact (Counted.scan_work_le _ _ _ (fun i _ => (ht i).2)).trans_eq (by rw [List.length_finRange])

end QLDPCEncoding.AddressLevel.Meter
