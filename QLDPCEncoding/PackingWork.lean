import QLDPCEncoding.ForestCost
import QLDPCEncoding.IntegerBatches

namespace QLDPCEncoding.AdditiveFFT.EvalTree
open TailEvaluation Finset
noncomputable section
variable {m k q L B : ℕ} {D : ℝ} {K : Type} [Fintype K] [DecidableEq K]

theorem packTasks_work (o : VisitOrder K) (t : K → Task) :
    (packTasks o t m k q).work ≤ 1+volume t*6 := by
  have hc : Fintype.card K ≤ volume t := by
    calc
      _ = ∑ _i : K, 1 := by simp
      _ ≤ _ := sum_le_sum fun i _ => Nat.one_le_two_pow
  rw [packTasks,scanPacks_work,visitLength]
  gcongr

omit [DecidableEq K] in
theorem batchKeys (o : VisitOrder K) (t : K → Task) (m k q : ℕ) :
    (packTasks o t m k q).value.2.flatten = o.items := by
  have h := scanPacks_spec (fun i => (t i).volume) (batchCap m k q)
    o.items (batchCap m k q) (fun i => by exact_mod_cast Iff.rfl)
  rw [packTasks,h.1,pack_flatten]

def assignBatches (width : K → ℕ) (bs : List (List K)) :=
  Counted.scan bs (PrefixAllocation.starts width 0)

theorem assignBatches_work (width : K → ℕ) (bs : List (List K)) (hn : bs.flatten.Nodup) :
    (assignBatches width bs).work = bs.length + 4*bs.flatten.length := by
  rw [assignBatches,Counted.scan_work]
  induction bs with
  | nil => simp
  | cons b bs ih =>
    rw [List.flatten_cons,List.nodup_append] at hn
    rw [List.map_cons,List.sum_cons,(PrefixAllocation.starts_spec width b 0 hn.1).2,
      ih hn.2.1,List.length_cons,List.flatten_cons,List.length_append]
    omega

def packingWork (s : Settings m L B q D) (k r : ℕ) {J : Type} [Fintype J] [DecidableEq J]
    (o : VisitOrder J) (t : J → Task) (h : ∀ i, Ready m L B q r D (t i)) : ℕ :=
  match r with
  | 0 => 0
  | r+1 =>
    let a := fun i => Classical.choice (growTree s.hpow s.hd B (t i) (h i).1
      (h i).first.1 (h i).first.2)
    (packTasks o t m k q).work + packingWork s k r (nextOrder a o) _ (familyReady a h)

/-- The integer next-fit traversal over all frontiers of the same
forest. The geometric decrease prevents a depth factor in the volume. -/
theorem packingWork_le (s : Settings m L B q D) (k r : ℕ) (o : VisitOrder K)
    (t : K → Task) (h : ∀ i, Ready m L B q r D (t i)) :
    packingWork s k r o t h ≤ r+12*volume t := by
  induction r generalizing K with
  | zero => simp [packingWork]
  | succ r ih =>
    let a := fun i => Classical.choice (growTree s.hpow s.hd B (t i) (h i).1
      (h i).first.1 (h i).first.2)
    rw [packingWork]
    apply (Nat.add_le_add (packTasks_work o _) (ih (nextOrder a o) _ (familyReady a h))).trans
    have := familyShrink a s h
    omega

end
end QLDPCEncoding.AdditiveFFT.EvalTree
