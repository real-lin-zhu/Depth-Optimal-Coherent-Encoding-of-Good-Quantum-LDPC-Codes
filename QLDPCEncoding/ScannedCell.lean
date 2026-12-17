import QLDPCEncoding.EdgeCatalog
import QLDPCEncoding.MeteredExtension

namespace QLDPCEncoding.AddressLevel.Meter
open BinaryAddress BinaryKernelElimination TailEvaluation GroupEnumeration
variable {I : Type} {B : AddressLevel I} {h a : ℕ} (M : Meter B)
    (G : GroupEnumeration B h) (u : Fin a ≃ I) (T : State (a*B.n))

def scannedCell (w : ℕ) (x : B.X) (i j : Fin T.size) : Counted Bit := do
  let free ← vectorRead w (digits w j.val) T.free w
  let col ← vectorRead w (digits w i.val) T.columns (a*B.n)
  match free,col with
  | some f,some c =>
    let e ← G.edgeRead u w f
    match e with
    | some (b,y) =>
      let z ← M.mul x y
      let key ← G.edgeKey u w b z
      let t ← vectorRead w key c 1
      return t.getD 0
    | none => return 0
  | _,_ => return 0

def cellBudget (h n d w b : ℕ) :=
  readBudget d w w + (readBudget d w n + (readBudget n w (2*w) +
    (b + (keyBudget h w + readBudget n w 1))))

set_option maxHeartbeats 600000 in
theorem scannedCell_spec (w : ℕ) (hw : a*B.n ≤ 2^w) (hd : T.size ≤ 2^w)
    (x : B.X) (i j : Fin T.size) :
    let t := M.scannedCell G u T w x i j
    t.value = (M.cell (B.edgeIndices u) T x i j).value ∧
    t.work ≤ cellBudget h (a*B.n) T.size w M.bound := by
  let e := B.edgeIndices u T.free[j.val]
  let z := (M.mul x e.2).value
  obtain ⟨ef,bf⟩ := vectorRead_spec w T.free w j hd
  obtain ⟨ec,bc⟩ := vectorRead_spec w T.columns (a*B.n) i hd
  obtain ⟨ee,be⟩ := G.edgeRead_spec u w hw T.free[j.val]
  obtain ⟨ek,bk⟩ := G.edgeKey_spec u w hw e.1 z
  obtain ⟨et,bt⟩ := vectorRead_spec w T.columns[i.val] 1 ((B.edgeIndices u).symm (e.1,z)) hw
  unfold z e at ek bk et bt
  simp only [scannedCell,Counted.bind_value,Counted.bind_work,ef,ec,ee,ek,et,Counted.pure_work,
    Counted.pure_value,Nat.add_zero]
  exact ⟨rfl,Nat.add_le_add bf (Nat.add_le_add bc (Nat.add_le_add be
    (Nat.add_le_add (M.mul_spec _ _).2 (Nat.add_le_add bk bt))))⟩

end QLDPCEncoding.AddressLevel.Meter
