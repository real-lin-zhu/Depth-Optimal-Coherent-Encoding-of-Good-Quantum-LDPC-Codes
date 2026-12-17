import QLDPCEncoding.SuffixAdder
import QLDPCEncoding.ChildOrder
import QLDPCEncoding.ConcurrentTables

namespace QLDPCEncoding.AdditiveFFT
open TailEvaluation RowMap

abbrev Active (U : Type) (r : ℕ) := {s : Finset U // s.card ≤ r}

abbrev Output {R U : Type} [DecidableEq U] (a : R → U) (T : Type) (r : ℕ) :=
  Σ s : Active U r, Children (T := T) a s.val

abbrev CoeffWork {R U : Type} [DecidableEq U] (a : R → U) (T : Type) (r p : ℕ) :=
  Σ s : Active U r, LocalWork R (Children (T := T) a s.val) p p

namespace Suffix
variable {U R T : Type} {d n m : ℕ} (u : Fin d ≃ U) (r : ℕ)

def translate : Active (Fin d) r ≃ Active U r :=
  u.finsetCongr.subtypeEquiv (by intro s; simp [Equiv.finsetCongr_apply])

def activeMasks :=
  (selectMasks (fun s : Finset (Fin d) => s.card ≤ r)).map (translate u r)

theorem activeMasks_spec :
    (activeMasks u r).Nodup ∧ (∀ s, s ∈ activeMasks u r) ∧
    (activeMasks u r).length ≤ 2^d := by
  obtain ⟨hn,ha⟩ := selected (fun s : Finset (Fin d) => s.card ≤ r)
  refine ⟨hn.map (translate u r).injective,fun s => ?_,?_⟩
  · exact List.mem_map.mpr ⟨_,ha ((translate u r).symm s),(translate u r).apply_symm_apply _⟩
  · unfold activeMasks selectMasks
    rw [List.length_map]
    exact (List.length_filterMap_le _ _).trans_eq (by simp [masks])

variable [Fintype R] [Fintype T] [DecidableEq U] [DecidableEq R] [DecidableEq T]
    (i : Fin m ≃ R) (j : Fin n ≃ T) (a : R → U) {p : ℕ} (hp : n+m ≤ 2^p)
    (M : Matrix (Fin m) (Fin n) Bit)

/-- The matrix is common to all suffixes. Each suffix supplies its own
mask to elimination and its own ordered set of residual wires. -/
def oneProgram (s : Active U r) :=
  TableProgram.stage (numberedMap i (childOrder i j a s.val)
    (show m ≤ 2^p by omega) (childOrder_bound i a s.val hp)
    (readMatrix i j a s.val (tables M (flags i a s.val)).value))

def batch :=
  let P := oneProgram r i j a hp M
  let L := TableProgram.inOrder P _ (activeMasks_spec u r).1 (12*p+12)
  L.place (CleanAddition.tableLayout (X := fun _ : Active U r => R)
    (Y := fun s => Children (T := T) a s.val)
    (V := fun s => LocalWork R (Children (T := T) a s.val) p p)).toEmbedding

end Suffix
end QLDPCEncoding.AdditiveFFT
