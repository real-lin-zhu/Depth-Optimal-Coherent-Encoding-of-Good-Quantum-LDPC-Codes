import QLDPCEncoding.Counted
import QLDPCEncoding.FreeSeed

namespace QLDPCEncoding.FreeSeed.Arithmetic

abbrev Record := List Bit

/-- Scan the first record until the first differing bit or the end.
One additional comparison checks termination of the records. -/
def compareBits : Record → Record → Counted Bool
  | [], [] => ⟨true,1⟩
  | [], _ :: _ | _ :: _, [] => ⟨false,1⟩
  | x :: xs, y :: ys =>
    if x = y then
      let z := compareBits xs ys
      ⟨z.value,z.work+1⟩
    else ⟨false,1⟩

theorem compareBits_spec (x y : Record) :
    ((compareBits x y).value = true ↔ x = y) ∧ (compareBits x y).work ≤ x.length+1 := by
  induction x generalizing y with
  | nil => cases y <;> simp [compareBits]
  | cons a x ih =>
    cases y with
    | nil => simp [compareBits]
    | cons b y =>
      obtain ⟨he,hw⟩ := ih y
      by_cases h : a = b
      · simp [compareBits,h,he,hw]
      · simp [compareBits,h]

def present (x : Record) : List Record → Counted Bool
  | [] => ⟨false,1⟩
  | y :: ys =>
    let eq := compareBits x y
    if eq.value then ⟨true,eq.work⟩ else
      let a := present x ys
      ⟨a.value,eq.work+a.work⟩

theorem present_spec (x : Record) (ys : List Record) :
    ((present x ys).value = true ↔ x ∈ ys) ∧
      (present x ys).work ≤ ys.length*(x.length+1)+1 := by
  induction ys with
  | nil => simp [present]
  | cons y ys ih =>
    obtain ⟨he,hw⟩ := compareBits_spec x y
    obtain ⟨ha,hb⟩ := ih
    simp only [present,List.length_cons,Nat.succ_mul,List.mem_cons]
    split
    · rename_i h
      exact ⟨iff_of_true rfl (Or.inl (he.mp h)),by dsimp; omega⟩
    · rename_i h
      have hn := mt he.mpr h
      simp only [ha,hn,false_or,true_and]
      omega

def removeDuplicates : List Record → Counted (List Record)
  | [] => ⟨[],1⟩
  | x :: xs =>
    let z := removeDuplicates xs
    let b := present x xs
    ⟨if b.value then z.value else x :: z.value, b.work+z.work+1⟩

theorem removeDuplicates_value (xs : List Record) :
    (removeDuplicates xs).value = xs.dedup := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [removeDuplicates,(present_spec x xs).1,ih,List.dedup_cons]
    split <;> simp_all

theorem removeDuplicates_work (xs : List Record) (d : ℕ) (h : ∀ x ∈ xs, x.length ≤ d) :
    (removeDuplicates xs).work ≤ xs.length*(xs.length*(d+1)+2)+1 := by
  induction xs with
  | nil => simp [removeDuplicates]
  | cons x xs ih =>
    have ht := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
    have hx := ((present_spec x xs).2).trans (show xs.length*(x.length+1)+1 ≤
        xs.length*(d+1)+1 by have := h x (by simp); gcongr)
    simp only [removeDuplicates,List.length_cons]
    have hf : xs.length*(d+1) ≤ (xs.length+1)*(d+1) := by gcongr; omega
    have hg := Nat.mul_le_mul_left xs.length (Nat.add_le_add_right hf 2)
    rw [Nat.succ_mul xs.length (_ + 2)]
    omega

end QLDPCEncoding.FreeSeed.Arithmetic
