import QLDPCEncoding.TannerIndexedWorklist
import QLDPCEncoding.TannerParallelCircuit

/-!
# Indexed recovery from reported check bits

The initializer writes the visible and readout words from the same two
patch formulas as the parallel decoder. The worklist then uses indexed
grid updates, and the output is the accumulated readout.
-/

namespace QLDPCEncoding.Tanner

open QEC.Coding

noncomputable section

variable {A B G I : Type} [Group G] [Fintype A] [Fintype B] [Fintype G] [Fintype I]
  [DecidableEq A] [DecidableEq B] [DecidableEq G] [DecidableEq I]
  (L : PairedLabels A G) (R : PairedLabels B G) {CA : LinearCode Bit A} {CB : LinearCode Bit B}
  (P : Bits (Face A B G) →ₗ[Bit] Bits I) (checksAt : I → Vertex G) (side : Bool) (reported : Bits I)

private def measuredIndexedInitialization : Bits (Bool × Face A B G) :=
  bitBoolEquiv.symm ∘ (measuredInitialLayer L R P checksAt side).eval (bitBoolEquiv ∘ reported)

private theorem measuredIndexedInitialization_eq :
    measuredIndexedInitialization L R P checksAt side reported = measuredInitialState L R P checksAt side reported := by
  rw [measuredIndexedInitialization, eval_measuredInitialLayer]
  funext p
  exact bitBoolEquiv.symm_apply_apply _

def measuredIndexedWorklistCorrection (order : List (LocalMove CA CB)) : Bits (Face A B G) :=
  let initial := measuredIndexedInitialization L R P checksAt side reported
  let trace := descendWorklist L R order (fun p => initial (false, p)) Finset.univ.toList
  indexedReadoutReplay L R side trace.moves (fun p => initial (true, p))

theorem measuredIndexedWorklistCorrection_eq (order : List (LocalMove CA CB)) :
    measuredIndexedWorklistCorrection L R P checksAt side reported order =
      measuredWorklistCorrection L R order side P checksAt reported := by
  unfold measuredIndexedWorklistCorrection measuredWorklistCorrection
  rw [measuredIndexedInitialization_eq]
  let p := measuredClassPatches L R P checksAt reported side
  exact (worklistCorrection_indexed L R order side (p false) (p true)).symm

/-- The first term counts initializer formula nodes. The additional
`3 * n` accounts for the two state writes and one output read per face. -/
def measuredIndexedWorklistOperations (order : List (LocalMove CA CB)) : ℕ :=
  let initial := measuredIndexedInitialization L R P checksAt side reported
  let trace := descendWorklist L R order (fun p => initial (false, p)) Finset.univ.toList
  (measuredInitialLayer L R P checksAt side).size +
    trace.indexedOperations (Fintype.card A ^ 2) + 3 * Fintype.card (Face A B G)

def indexedRecoveryCoefficient (gridSize checksPerGrid : ℕ) : ℕ :=
  2 * (6 * 2 ^ (2 * checksPerGrid)) + indexedWorklistCoefficient gridSize + 3

theorem measuredIndexedWorklistOperations_le [Nonempty A] [Nonempty B] (order : List (LocalMove CA CB))
    (hwhole : ∀ m, m ∈ order) (hΔ : Fintype.card B = Fintype.card A)
    (k : ℕ) (hchecks : ∀ v, (checksAtVertex checksAt v).card ≤ k) :
    let n := Fintype.card (Face A B G)
    let d := Fintype.card A ^ 2
    measuredIndexedWorklistOperations L R P checksAt side reported order ≤
      indexedRecoveryCoefficient d k * n := by
  let n := Fintype.card (Face A B G)
  let d := Fintype.card A ^ 2
  let z : Bits (Face A B G) := fun p => measuredIndexedInitialization L R P checksAt side reported (false, p)
  have hi := measuredInitialLayer_size_le L R P checksAt side k hchecks
  have hw := descendWorklist_indexedOperations_le L R order hwhole z hΔ
  calc
    _ ≤ 2 * n * (6 * 2 ^ (2 * k)) + indexedWorklistCoefficient d * n + 3 * n :=
      Nat.add_le_add_right (Nat.add_le_add hi hw) _
    _ = _ := by unfold indexedRecoveryCoefficient; ring

end

end QLDPCEncoding.Tanner
