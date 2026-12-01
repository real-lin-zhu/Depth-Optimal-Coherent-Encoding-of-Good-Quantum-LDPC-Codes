import QLDPCEncoding.TannerIndexedMoves
import QLDPCEncoding.TannerWorklist

/-!
# Indexed work of mismatch descent

A visit reads one local grid and consults a fixed table. The queue
accounts for its pushes and pops, and a successful move uses indexed
read, add and write operations on the visible and readout words.
-/

namespace QLDPCEncoding.Tanner

open QEC.Coding

noncomputable section

variable {A B G : Type} [Group G] [Fintype A] [Fintype B] [Fintype G]
  [DecidableEq A] [DecidableEq B] [DecidableEq G]
  (L : PairedLabels A G) (R : PairedLabels B G) {CA : LinearCode Bit A} {CB : LinearCode Bit B}

def indexedReadoutReplay (side : Bool) (moves : List (VertexMove (G := G) CA CB)) (r : Bits (Face A B G)) : Bits (Face A B G) :=
  moves.foldl (fun w m => m.indexedReadout L R side w) r

theorem worklistCorrection_indexed (order : List (LocalMove CA CB)) (side : Bool) (p₀ p₁ : Bits (Face A B G)) :
    worklistCorrection L R order side p₀ p₁ = indexedReadoutReplay L R side
      (descendWorklist L R order (p₀ + p₁) Finset.univ.toList).moves p₀ := by
  simp only [worklistCorrection, indexedReadoutReplay, LocalDescent.run, VertexMove.indexedReadout_eq]

/-- Every initial or requeued grid is popped once. -/
theorem descendWorklist_visits_eq (order : List (LocalMove CA CB)) (z : Bits (Face A B G)) (todo : List (Vertex G)) :
    let trace := descendWorklist L R order z todo
    trace.visits = todo.length + (trace.moves.map fun m => (gridNeighbors L R m.vertex).card).sum := by
  dsimp only
  cases todo with
  | nil => simp [descendWorklist]
  | cons v tail =>
    rw [descendWorklist]
    split
    · have ih := descendWorklist_visits_eq order z tail
      dsimp only at ih
      simp only [List.length_cons]
      omega
    · rename_i d hd
      let m := moveAtVertex v d
      let z' := m.indexedEffect L R z
      let next := (gridNeighbors L R v).toList ++ tail
      have hlocal : HammingWeight z' < HammingWeight z := by
        rw [show z' = z + m.effect L R from m.indexedEffect_eq L R z]
        exact firstLocalImprovement_some L R hd
      have ih := descendWorklist_visits_eq order z' next
      dsimp only at ih
      have hnext : next.length = (gridNeighbors L R v).card + tail.length := by
        simp [next]
      let result := descendWorklist L R order z' next
      change result.visits + 1 = tail.length + 1 +
        ((gridNeighbors L R m.vertex).card + (result.moves.map fun u => (gridNeighbors L R u.vertex).card).sum)
      change result.visits = next.length + (result.moves.map fun u => (gridNeighbors L R u.vertex).card).sum at ih
      have hm : m.vertex = v := rfl
      rw [hm]
      omega
termination_by (HammingWeight z, todo.length)
decreasing_by
  · apply Prod.Lex.right
    exact Nat.lt_succ_self _
  · apply Prod.Lex.left
    exact hlocal

/-- Indexed operations with the incidence lists and local table supplied.
Each visit charges the queue address read, push, pop, local address and
bit reads, lookup and result test. Each grid update charges the address,
current bit and patch bit reads, then the XOR and write. -/
def WorklistTrace.indexedOperations {Move : Type} (trace : WorklistTrace Move) (gridSize : ℕ) : ℕ :=
  (2 * gridSize + 5) * trace.visits + 10 * gridSize * trace.moves.length

def indexedWorklistCoefficient (gridSize : ℕ) : ℕ :=
  (2 * gridSize + 5) * (5 + 3 * gridSize) + 10 * gridSize

theorem descendWorklist_indexedOperations_le [Nonempty A] [Nonempty B] (order : List (LocalMove CA CB))
    (hwhole : ∀ m, m ∈ order) (z : Bits (Face A B G)) (hΔ : Fintype.card B = Fintype.card A) :
    let d := Fintype.card A ^ 2
    let n := Fintype.card (Face A B G)
    (descendWorklist L R order z Finset.univ.toList).indexedOperations d ≤ indexedWorklistCoefficient d * n := by
  let trace := descendWorklist L R order z Finset.univ.toList
  let d := Fintype.card A ^ 2
  let n := Fintype.card (Face A B G)
  have hvisits : trace.visits ≤ (5 + 3 * d) * n := descendWorklist_visits_le L R order hwhole z hΔ
  obtain ⟨hstep, _, _⟩ := descendWorklist_spec L R order hwhole z Finset.univ.toList
    (fun v _ => Finset.mem_toList.mpr (Finset.mem_univ v)) hΔ
  have hmoves : trace.moves.length ≤ n := (Nat.le_add_right _ _).trans (hstep.trans (Finset.card_le_univ (hammingSupport z)))
  change (2 * d + 5) * trace.visits + 10 * d * trace.moves.length ≤ _
  calc
    _ ≤ (2 * d + 5) * ((5 + 3 * d) * n) + 10 * d * n :=
      Nat.add_le_add (Nat.mul_le_mul_left _ hvisits) (Nat.mul_le_mul_left _ hmoves)
    _ = _ := by unfold indexedWorklistCoefficient; ring

end

end QLDPCEncoding.Tanner
