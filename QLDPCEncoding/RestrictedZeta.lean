import QLDPCEncoding.DegreeTailEvaluation
import QLDPCEncoding.RestrictedProduct

namespace QLDPCEncoding.TailEvaluation
noncomputable section
open Finset

variable {I : Type} [DecidableEq I] (E : Finset (Finset I))

def ClosedBelow := ∀ s ∈ E, ∀ t : Finset I, t ⊆ s → t ∈ E

variable (h : ClosedBelow E)

abbrev Top (i : I) := {s : E // i ∈ s.val}

def pairAt (i : I) : GatePlacement (Top E i) (Top E i) E where
  control := ⟨fun s => ⟨s.val.val.erase i,h _ s.val.property _ (erase_subset _ _)⟩,by
    intro a b he
    apply Subtype.ext
    apply Subtype.ext
    have hx : a.val.val.erase i = b.val.val.erase i := congrArg (fun p : E => p.val) he
    simpa [insert_erase a.property,insert_erase b.property] using congrArg (insert i) hx⟩
  target := ⟨Subtype.val,Subtype.val_injective⟩
  separate a b he := by
    have hx : a.val.val.erase i = b.val.val := congrArg (fun p : E => p.val) he
    exact notMem_erase i a.val.val (hx.symm ▸ b.property)

def restrictedStage (i : I) :=
  (pairAt E h i).emit (BorrowedReadout.copy (Top E i))

theorem restrictedStageRun [Fintype I] (i : I) (v : Bits E) (x : Bits (Finset I))
    (hx : ∀ s : E, v s = x s.val) (s : E) :
    CNOT.run (restrictedStage E h i) v s = CNOT.run (stage i) x s.val := by
  rw [stageRun]
  split
  · rename_i hi
    let a : Top E i := ⟨s,hi⟩
    have he := (pairAt E h i).run_emit_target (BorrowedReadout.copy (Top E i)) v a
    rw [BorrowedReadout.copy,Matching.linear_ofEquiv] at he
    exact he.trans (congrArg₂ (· + ·) (hx s) (hx ((pairAt E h i).control a)))
  · rename_i hi
    exact ((pairAt E h i).run_emit_off_target (BorrowedReadout.copy (Top E i)) v s
      (fun t e => hi (by rw [← e]; exact t.property))).trans (hx s)

variable [Fintype I]

def zetaProgram : TableProgram E where
  layers := (univ : Finset I).toList.reverse.map (restrictedStage E h)
  valid := by
    intro l hl
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hl
    exact List.Pairwise.imp_of_mem (fun ha hb hne =>
      GatePlacement.emitted_gates_disjoint _ _ ha hb hne) (GatePlacement.emit_nodup _ _)

def zeta := CNOT.linearRun (zetaProgram E h).layers.flatten

theorem zetaRun (v : Bits E) (x : Bits (Finset I)) (hx : ∀ s : E, v s = x s.val) (s : E) :
    zeta E h v s = ∑ t ∈ s.val.powerset, x t := by
  have aux (l : List I) (u : Bits E) (y : Bits (Finset I)) (hy : ∀ s : E, u s = y s.val) :
      CNOT.run (l.map (restrictedStage E h)).flatten u s =
        CNOT.run (l.map stage).flatten y s.val := by
    induction l generalizing u y with
    | nil => exact hy s
    | cons i l ih =>
      simp only [List.map_cons,List.flatten_cons,CNOT.run_append]
      exact ih _ _ (restrictedStageRun E h i u y hy)
  rw [← fullRun,zeta,CNOT.linearRun_apply]
  exact aux _ _ _ hx

end
end QLDPCEncoding.TailEvaluation
