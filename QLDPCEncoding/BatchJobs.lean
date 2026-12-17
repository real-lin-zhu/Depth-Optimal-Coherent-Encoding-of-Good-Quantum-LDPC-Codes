import QLDPCEncoding.SuffixBatch
import QLDPCEncoding.SectionJob

namespace QLDPCEncoding.AdditiveFFT.Suffix

variable {R U T : Type} [DecidableEq U] {d m n p : ℕ}
    (u : Fin d ≃ U) (r : ℕ) (i : Fin m ≃ R) (j : Fin n ≃ T) (a : R → U)
    (hp : n+m ≤ 2^p) (M : Matrix (Fin m) (Fin n) Bit)

def job (S : Finset U) : SectionJob :=
  let f := flags i a S
  ⟨m,n,masked M f,f⟩

def jobs := (activeMasks u r).map fun s => job i a M s.val

theorem jobs_spec {L : ℕ} (h : n+m ≤ 2^(10*L+1)) :
    (jobs u r i a M).length ≤ 2^d ∧
    (∀ z ∈ jobs u r i a M, z.Fits L) ∧
    ∀ s : Active U r, job i a M s.val ∈ jobs u r i a M := by
  obtain ⟨_,ha,hl⟩ := activeMasks_spec u r
  refine ⟨by simpa only [jobs,List.length_map] using hl,?_,?_⟩
  · intro z hz
    obtain ⟨s,_,rfl⟩ := List.mem_map.mp hz
    exact h
  · intro s
    exact List.mem_map.mpr ⟨s,ha s,rfl⟩

/-- The concrete shared columns and the work count used by the residual
table are those of the job at the corresponding position in the scan. -/
theorem job_tables (S : Finset U) :
    let c := (job i a M S).compute
    let t := tables M (flags i a S)
    t.value.1 = c.value ∧ t.work = c.work + m*(m*(5*n+3)) := ⟨rfl,rfl⟩

variable [Fintype R] [Fintype T] [DecidableEq R] [DecidableEq T]

theorem oneCost (s : Active U r) :
    let P := oneProgram r i j a hp M s
    P.depth = 6*p+5 ∧ P.gates ≤ (12*p+12)*(2^p)^2 := by
  intro P
  let out := childOrder i j a s.val
  let K := n + (residualRows i a s.val).length
  have hk : K ≤ 2^p := childOrder_bound i a s.val hp
  have hm : m ≤ 2^p := by omega
  obtain ⟨hd,hg⟩ := RowMap.numberedMap_cost i out hm hk
    (readMatrix i j a s.val (tables M (flags i a s.val)).value)
  exact ⟨hd.trans (by omega),hg.trans (mapBudget hm hk)⟩

variable [Fintype U]

theorem batchCost :
    let B := batch u r i j a hp M
    B.depth = 12*p+12 ∧ B.gates ≤ 2^d * ((12*p+12)*(2^p)^2) := by
  let P := oneProgram r i j a hp M
  obtain ⟨hn,ha,hl⟩ := activeMasks_spec u r
  have h (s : Active U r) : (P s).depth ≤ 12*p+12 :=
    (oneCost r i j a hp M s).1.le.trans (show 6*p+5 ≤ 12*p+12 by omega)
  refine ⟨(TableProgram.placeDepth _ _).trans (TableProgram.inOrderDepth P _ hn _),?_⟩
  apply (TableProgram.placeGates _ _).le.trans
  rw [TableProgram.inOrderGates P _ hn ha _ h]
  have hc : Fintype.card (Active U r) ≤ 2^d := by
    apply (Fintype.card_le_of_injective _ (@Subtype.val_injective (Finset U)
      (fun S => S.card ≤ r))).trans
    rw [Fintype.card_finset,← Fintype.card_congr u,Fintype.card_fin]
  exact (Finset.sum_le_sum (fun s _ => (oneCost r i j a hp M s).2)).trans
    (by rw [Finset.sum_const,Finset.card_univ,smul_eq_mul]; exact Nat.mul_le_mul_right _ hc)

omit [Fintype U] [Fintype R] [DecidableEq R] in
theorem tableScan {L : ℕ} (h : n+m ≤ 2^(10*L+1)) :
    ((activeMasks u r).map (fun s => (tables M (flags i a s.val)).work)).sum =
      ((jobs u r i a M).map fun z => z.compute.work).sum +
        (jobs u r i a M).length * (m*(m*(5*n+3))) ∧
    ((jobs u r i a M).map fun z => z.compute.work).sum ≤
      2^d * (20*(2^(10*L+1)+1)^4) := by
  constructor
  · simp only [jobs,List.map_map,Function.comp_def,List.length_map]
    generalize activeMasks u r = xs
    induction xs with
    | nil => simp
    | cons s xs ih =>
      rw [List.map_cons,List.map_cons,List.sum_cons,List.sum_cons,List.length_cons,
        Nat.succ_mul,ih,(job_tables i a M s.val).2]
      omega
  · obtain ⟨hl,hf,_⟩ := jobs_spec u r i a M h
    apply le_trans _ (Nat.mul_le_mul_right _ hl)
    generalize jobs u r i a M = xs at hf ⊢
    induction xs with
    | nil => simp
    | cons z zs ih =>
      rw [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul,Nat.add_comm]
      refine Nat.add_le_add (ih (fun y hy => hf y (List.mem_cons_of_mem _ hy))) ?_
      have hz := hf z (by simp)
      unfold SectionJob.Fits at hz
      exact (BinaryKernelElimination.section_work z.matrix z.active).trans
        (sectionBudget _ _ _ (by omega) (by omega))

end QLDPCEncoding.AdditiveFFT.Suffix
