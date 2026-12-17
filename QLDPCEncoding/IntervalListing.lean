import QLDPCEncoding.RawPlacement
import QLDPCEncoding.PackedInterval

namespace QLDPCEncoding.AdditiveFFT.EvalTree
open PrefixAllocation
noncomputable section
variable {m L q depth : ℕ} {D : ℝ} {K : Type} [DecidableEq K]
  {t : K → Task} {n : K → ℕ} (trees : ∀ i, EvalTree m L D (t i) (n i))

def rowCost (i : K) := 2*(trees i).recombination + (t i).volume

theorem traceJobs {bs : List (List K)} {layers}
    (h : TableStep.Trace (rowPlacement trees q depth) bs layers)
    (w b : ℕ) (key : K ↪ ℕ) (num : BatchMemory trees → Fin b) :
    ∃ js : List Job,
      (runJobs w b js).value = some (layers.flatten.map (ends (addr num))) ∧
      (runJobs w b js).work ≤ scheduleBudget w (rowCost trees) bs +
        ((bs.flatten.map (rowCost trees)).sum + bs.length)*(w+1) ∧
      layers.flatten.length = (bs.flatten.map (rowCost trees)).sum := by
  induction h with
  | nil => exact ⟨[],rfl,Nat.zero_le _,rfl⟩
  | @cons l ls p layers hl _ ih =>
    obtain ⟨js,e,c,d⟩ := ih
    obtain ⟨_,ks,he,⟨W,A,_,_,_,_,ha,ok⟩,hg⟩ := hl
    let key' : ↥l.toFinset ↪ ℕ := ⟨fun i => key i.val,fun _ _ e => Subtype.ext (key.injective e)⟩
    let sizes := fun i => Fintype.card (W i).postBank.index.carrier
    let ord := fun i => (W i).postBank.address
    let inc := TableStep.includeRows (X := fun i => (trees i).boundary.dst.carrier)
      (Y := fun i => (t i).Out) l
    let j : Job := ⟨records sizes key' ks,
      A.layers.flatten.map (ends (name key' sizes ord inc num))⟩
    have hk : ks.length = l.length := by simpa using congrArg List.length he
    change p.program.gates = (l.map (rowCost trees)).sum at hg
    have hj : j.gates.length = (l.map (rowCost trees)).sum :=
      (List.length_map _).trans (ha.trans hg)
    have hr : (j.run w b).value = some (p.program.layers.flatten.map (ends (addr num))) ∧
        (j.run w b).work ≤ gateBudget w l.length (l.map (rowCost trees)).sum := by
      unfold j
      rw [run_eq,← hk,← hg]
      exact ok w b key' num
    obtain ⟨a,u⟩ := hr
    refine ⟨j::js,?_,?_,?_⟩
    · simp only [runJobs,Counted.bind_value,a,e,List.flatten_append,List.map_append]
      rfl
    · simp only [runJobs,Counted.bind_work,hj,List.flatten_cons,List.map_append,
        List.sum_append,List.length_cons]
      refine (Nat.add_le_add u (Nat.add_le_add_right c _)).trans ?_
      rw [scheduleBudget,scheduleBudget,List.map_cons,List.sum_cons]
      exact le_of_eq (by ring)
    · rw [List.flatten_append,List.length_append,d,List.flatten_cons,List.map_append,List.sum_append]
      exact congrArg (· + _) hg

/-- Physical address pass over a packed interval, given the pre-placement jobs.
The output lists controls and targets in exactly the execution order. -/
theorem listPlacedInterval {bs : List (List K)} {A : CleanAddition (batchMap trees) (Fin (3*q))}
    (h : IntervalPlacement trees q depth bs A)
    (w b : ℕ) (key : K ↪ ℕ) (num : BatchMemory trees → Fin b) :
    let size := bs.flatten.length + A.layers.flatten.length + bs.length
    let f := addr (n := 3*q) num ∘ (Equiv.sumAssoc (Sources trees) (FamilyOut t) (Fin (3*q))).symm
    ∃ js : List Job, (runJobs w b js).value = some (A.layers.flatten.map (ends f)) ∧
      (runJobs w b js).work ≤ size*(unitBudget w size + (w+1)) := by
  obtain ⟨layers,ht,ha⟩ := h
  obtain ⟨js,e,c,d⟩ := traceJobs trees ht w b key num
  refine ⟨js,e.trans ?_,c.trans ?_⟩
  · rw [ha,CNOT.flatten_embedLayers,List.map_map]
    congr 2
    funext g
    simp [ends,Function.comp_def,CNOT.embed]
  · rw [ha,CNOT.flatten_embedLayers,List.length_map,d,Nat.mul_add _ (unitBudget _ _)]
    exact Nat.add_le_add (scheduleBudget_le _ _ _ _ le_rfl)
      (Nat.mul_le_mul_right _ (by omega))

end
end QLDPCEncoding.AdditiveFFT.EvalTree
