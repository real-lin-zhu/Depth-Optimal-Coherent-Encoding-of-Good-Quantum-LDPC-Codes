import QLDPCEncoding.NodeProgram
import QLDPCEncoding.DescriptorCount

namespace QLDPCEncoding.AdditiveFFT

abbrev TaskWriter := List TaskCode → Counted (List TaskCode)

/-- Thread a suffix through the traversal, so completed subtrees are
never recopied when an ancestor returns. -/
def visitTasks (f : TaskCode → TaskWriter) : List TaskCode → TaskWriter
  | [], tail => ⟨tail,1⟩
  | x::xs, tail => do
    let rest ← visitTasks f xs tail
    let out ← f x rest
    (⟨out,3⟩ : Counted _)

theorem visitTasks_spec (f : TaskCode → TaskWriter) (out : TaskCode → List TaskCode)
    (cost : TaskCode → ℕ) (c : ℕ)
    (h : ∀ x tail, (f x tail).value = out x ++ tail ∧ (f x tail).work+10 ≤ cost x*c)
    (xs tail : List TaskCode) :
    (visitTasks f xs tail).value = xs.flatMap out ++ tail ∧
    (visitTasks f xs tail).work + xs.length*7 ≤ 1+(xs.map cost).sum*c := by
  induction xs with
  | nil => simp [visitTasks]
  | cons x xs ih =>
    obtain ⟨e,b⟩ := h x (visitTasks f xs tail).value
    simp only [visitTasks,Counted.bind_value,Counted.bind_work,e,
      List.flatMap_cons,List.append_assoc,List.length_cons,List.map_cons,List.sum_cons,add_mul]
    refine ⟨by rw [ih.1],?_⟩
    omega

def endTask (d k : ℕ) : TaskWriter := fun tail => ⟨⟨d,k,false⟩::tail,4⟩

def visitTree (m L : ℕ) : ℕ → ℕ → ℕ → TaskWriter
  | 0,d,k => endTask d k
  | n+1,d,k => fun tail => do
    let xs ← nodeProgram m L d k
    visitTasks (fun x => if x.stop then endTask x.dim x.cap
      else visitTree m L n x.dim x.cap) xs tail

def visitUnit (L : ℕ) := nodeBase L + 20

theorem visitTree_spec (m L n d k : ℕ) (tail : List TaskCode) :
    (visitTree m L n d k tail).value = frontierScan m L n d k ++ tail ∧
    (visitTree m L n d k tail).work+10 ≤ descriptorCount m L n d k*visitUnit L := by
  induction n generalizing d k tail with
  | zero =>
    simp only [visitTree,endTask,frontierScan,List.singleton_append,descriptorCount,one_mul,
      visitUnit]
    exact ⟨trivial,by omega⟩
  | succ n ih =>
    obtain ⟨a,b⟩ := nodeProgram_spec m L d k
    obtain ⟨e,c⟩ := visitTasks_spec
      (fun x => if x.stop then endTask x.dim x.cap else visitTree m L n x.dim x.cap)
      (fun x => if x.stop then [⟨x.dim,x.cap,false⟩] else frontierScan m L n x.dim x.cap)
      (fun x => if x.stop then 1 else descriptorCount m L n x.dim x.cap)
      (visitUnit L) (by
        intro x ys
        by_cases h : x.stop
        · simp only [h,if_true,endTask,List.singleton_append,one_mul,visitUnit]
          exact ⟨trivial,by omega⟩
        · simpa only [h,Bool.false_eq_true,if_false] using ih x.dim x.cap ys)
      (nodeSchedule m L d k) tail
    simp only [visitTree,Counted.bind_value,Counted.bind_work,a,frontierScan,e,
      descriptorCount,add_mul,one_mul]
    have hu : visitUnit L = nodeBase L + 20 := rfl
    exact ⟨trivial,by omega⟩

open EvalTree

def visitPlan (m L B : ℕ) : ℕ → List TaskCode → Counted (List TaskCode)
  | 0,xs => ⟨xs,1⟩
  | r+1,xs => do
    let ys ← visitTasks (fun x => visitTree m L B x.dim x.cap) xs []
    visitPlan m L B r ys

theorem visitPlan_spec (m L B k q r : ℕ) (xs : List TaskCode) :
    (visitPlan m L B r xs).value = (planIntervals m L B k q r xs).terminal ∧
    (visitPlan m L B r xs).work ≤ r+1+countPlan m L B r xs * visitUnit L := by
  induction r generalizing xs with
  | zero =>
    rw [visitPlan,planIntervals]
    exact ⟨rfl,Nat.le_add_right _ _⟩
  | succ r ih =>
    obtain ⟨e,b⟩ := visitTasks_spec (fun x => visitTree m L B x.dim x.cap)
      (fun x => frontierScan m L B x.dim x.cap)
      (fun x => descriptorCount m L B x.dim x.cap)
      (visitUnit L) (fun x tail => visitTree_spec m L B x.dim x.cap tail) xs []
    rw [List.append_nil] at e
    obtain ⟨he,hb⟩ := ih (xs.flatMap fun x => frontierScan m L B x.dim x.cap)
    simp only [visitPlan,Counted.bind_value,Counted.bind_work,e,planIntervals,
      countPlan,countStage,add_mul]
    exact ⟨he,by omega⟩

end QLDPCEncoding.AdditiveFFT
