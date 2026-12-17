import QLDPCEncoding.WireSimulation

namespace QLDPCEncoding.CNOT
variable {W : Type} {n a b : ℕ} (order : Fin n ≃ W)
    (src : Fin a → W) (dst : Fin b → W) (gs : List (CNOT W))

def columnInput (j : Fin a) : Vector Bit n :=
  Vector.ofFn fun k => if k = order.symm (src j) then 1 else 0

def columnRun (j : Fin a) : Counted (Vector Bit b) := do
  let x ← (⟨columnInput order src j, 2*n+1⟩ : Counted _)
  let y ← simulate order x gs
  (⟨Vector.ofFn fun i => readBits order y (dst i), 2*b⟩ : Counted _)

def circuitColumns : Counted (Matrix (Fin b) (Fin a) Bit) := do
  let cols ← Counted.scan (List.finRange a) (columnRun order src dst gs)
  return fun i j => (cols[j.val]?.getD (Vector.replicate b 0))[i.val]

theorem circuitColumns_work :
    (circuitColumns order src dst gs).work ≤ a*(2*n+1+(gs.length*(4*n+2)+2*b)) := by
  rw [circuitColumns,Counted.bind_work,Counted.pure_work,Nat.add_zero]
  apply (Counted.scan_work_le _ _ (2*n+1+(gs.length*(4*n+2)+2*b)) ?_).trans_eq
    (by rw [List.length_finRange])
  intro i _
  rw [columnRun,Counted.bind_work,Counted.bind_work,simulate_work]

theorem circuitColumns_value [DecidableEq W] (i : Fin b) (j : Fin a) :
    (circuitColumns order src dst gs).value i j =
      run gs (Pi.single (src j) 1) (dst i) := by
  have h : readBits order (columnInput order src j) = Pi.single (src j) 1 := by
    funext w
    simp [readBits,columnInput,Pi.single_apply]
  simp [circuitColumns,columnRun,simulate_value,h]

end QLDPCEncoding.CNOT
