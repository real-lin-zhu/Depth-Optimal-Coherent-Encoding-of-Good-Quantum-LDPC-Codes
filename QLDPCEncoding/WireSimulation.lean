import QLDPCEncoding.PhysicalCNOT
import QLDPCEncoding.Counted

namespace QLDPCEncoding.CNOT
variable {W : Type} {n : ℕ}

/-- Evaluate a gate by a full sweep of the numbered register. -/
def sweep (order : Fin n ≃ W) (g : CNOT W) (x : Vector Bit n) : Vector Bit n :=
  let i := order.symm g.control
  let j := order.symm g.target
  Vector.ofFn fun k => x[k.val] + if j = k then x[i.val] else 0

def simulate (order : Fin n ≃ W) (x : Vector Bit n) :
    List (CNOT W) → Counted (Vector Bit n)
  | [] => pure x
  | g::gs => do
    let y ← (⟨sweep order g x, 4*n+2⟩ : Counted _)
    simulate order y gs

theorem simulate_work (order : Fin n ≃ W) (x : Vector Bit n) (gs : List (CNOT W)) :
    (simulate order x gs).work = gs.length*(4*n+2) := by
  induction gs generalizing x with
  | nil => simp [simulate]
  | cons g gs ih =>
    rw [simulate,Counted.bind_work,ih,List.length_cons,Nat.succ_mul gs.length,Nat.add_comm]

def readBits (order : Fin n ≃ W) (x : Vector Bit n) : Bits W :=
  fun w => x[(order.symm w).val]

theorem simulate_value [DecidableEq W] (order : Fin n ≃ W)
    (x : Vector Bit n) (gs : List (CNOT W)) :
    readBits order (simulate order x gs).value = run gs (readBits order x) := by
  induction gs generalizing x with
  | nil => rfl
  | cons g gs ih =>
    rw [simulate,Counted.bind_value,ih]
    change run gs (readBits order (sweep order g x)) = run gs (g.apply (readBits order x))
    congr 1
    funext w
    simp [readBits,sweep,apply]

end QLDPCEncoding.CNOT
