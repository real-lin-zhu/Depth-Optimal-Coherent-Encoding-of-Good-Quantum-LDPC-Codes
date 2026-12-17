import QLDPCEncoding.ScannedAction

namespace QLDPCEncoding.AddressLevel.Meter
open AddressOps.Edge BinaryAddress BinaryKernelElimination TailEvaluation GroupEnumeration
variable {I : Type} {B : AddressLevel I} {h a : ℕ}
    (G : GroupEnumeration B h) (u : Fin a ≃ I) (T : State (a*B.n))

def columnBits (w : ℕ) (key : List Bool) : Counted (Bits (Fin T.size)) :=
  let xs := T.columns.map fun c => vectorRead w key c 1
  ⟨fun i => xs[i.val].value.getD 0,(xs.toList.map Counted.work).sum⟩

theorem columnBits_spec (w : ℕ) (hw : a*B.n ≤ 2^w) (i : Fin (a*B.n)) :
    let t := columnBits T w (digits w i.val)
    t.value = (fun j => word T.columns[j.val] i) ∧
      t.work ≤ T.size*readBudget (a*B.n) w 1 := by
  constructor
  · funext j
    simp only [columnBits,Vector.getElem_map,(vectorRead_spec w _ 1 i hw).1]
    rfl
  · simp only [columnBits,Vector.toList_map,List.map_map,Function.comp_def]
    rw [← Counted.scan_work]
    exact (Counted.scan_work_le _ _ _ (fun c _ => (vectorRead_spec w c 1 i hw).2)).trans_eq
      (by rw [Vector.length_toList])

def scannedLabel (w : ℕ) (i : I) : Counted (Bits (Fin T.size)) := do
  let key ← G.edgeKey u w i B.ops.unit
  columnBits T w key

theorem scannedLabel_spec (w : ℕ) (hw : a*B.n ≤ 2^w) (i : I) :
    let t := scannedLabel G u T w i
    t.value = AddressOps.Edge.label B.ops (B.edgeIndices u) T i ∧
      t.work ≤ keyBudget h w + T.size*readBudget (a*B.n) w 1 := by
  obtain ⟨he,hb⟩ := G.edgeKey_spec u w hw i B.ops.unit
  obtain ⟨hv,hc⟩ := columnBits_spec T w hw ((B.edgeIndices u).symm (i,B.ops.unit))
  simp only [scannedLabel,Counted.bind_value,Counted.bind_work,he]
  exact ⟨hv,Nat.add_le_add hb hc⟩

end QLDPCEncoding.AddressLevel.Meter
