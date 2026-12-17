import QLDPCEncoding.Counted
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

namespace QLDPCEncoding.BitListing
variable {α : Type} (le : α → α → Bool) (w : ℕ)

/-- One comparison scans two w-bit keys. Copy the chosen record and
advance the cursor. An exhausted stream only needs a final copy. -/
def mergeRecords : List α → List α → Counted (List α)
  | [], ys => ⟨ys,ys.length*(w+1)⟩
  | x::xs, [] => ⟨x::xs,(xs.length+1)*(w+1)⟩
  | x::xs, y::ys =>
    if le x y then
      let z := mergeRecords xs (y::ys)
      ⟨x::z.value,3*w+3+z.work⟩
    else
      let z := mergeRecords (x::xs) ys
      ⟨y::z.value,3*w+3+z.work⟩
termination_by xs ys => xs.length + ys.length

theorem mergeRecords_spec (xs ys : List α) :
    (mergeRecords le w xs ys).value = List.merge xs ys le ∧
    (mergeRecords le w xs ys).work ≤ (xs.length+ys.length)*(3*w+3) := by
  induction xs,ys using mergeRecords.induct le w with
  | case1 ys =>
    simp only [mergeRecords,List.nil_merge,List.length_nil,zero_add,true_and]
    gcongr <;> omega
  | case2 x xs =>
    simp only [mergeRecords,List.merge_right,List.length_nil,List.length_cons,add_zero,true_and]
    gcongr <;> omega
  | case3 x xs y ys h ih =>
    rw [mergeRecords,List.merge,if_pos h,if_pos h]
    simp only [ih.1,true_and,List.length_cons]
    apply (Nat.add_le_add_left ih.2 _).trans
    simp only [List.length_cons]
    exact le_of_eq (by ring)
  | case4 x xs y ys h ih =>
    rw [mergeRecords,List.merge,if_neg h,if_neg h]
    simp only [ih.1,true_and,List.length_cons]
    apply (Nat.add_le_add_left ih.2 _).trans
    simp only [List.length_cons]
    exact le_of_eq (by ring)

/-- Each pass splits at the rounded-up midpoint, with a linear
scan and copy charge, and recursively merges the resulting lists. -/
def passes : ℕ → List α → Counted (List α)
  | 0, xs => ⟨xs,xs.length*(w+1)⟩
  | d+1, xs =>
    let k := (xs.length+1)/2
    let x := passes d (xs.take k)
    let y := passes d (xs.drop k)
    let z := mergeRecords le w x.value y.value
    ⟨z.value,xs.length*(2*w+2) + x.work + y.work + z.work⟩

private theorem splitMerge (xs : List α) :
    let k := (xs.length+1)/2
    List.merge ((xs.take k).mergeSort le) ((xs.drop k).mergeSort le) le = xs.mergeSort le := by
  dsimp only
  match xs with
  | [] => simp
  | [x] => simp
  | x::y::zs =>
    conv => rhs; rw [List.mergeSort]
    simp

theorem passes_spec (d : ℕ) (xs : List α) (hd : xs.length ≤ 2^d) :
    (passes le w d xs).value = xs.mergeSort le ∧
    (passes le w d xs).work ≤ xs.length*((5*d+1)*(w+1)) := by
  induction d generalizing xs with
  | zero =>
    cases xs with
    | nil => simp [passes]
    | cons x xs =>
      have : xs = [] := by simpa using hd
      simp [this,passes]
  | succ d ih =>
    rw [pow_succ] at hd
    let k := (xs.length+1)/2
    obtain ⟨ex,hx⟩ := ih (xs.take k) (by rw [List.length_take]; unfold k; omega)
    obtain ⟨ey,hy⟩ := ih (xs.drop k) (by rw [List.length_drop]; unfold k; omega)
    have hl : (xs.take k).length+(xs.drop k).length = xs.length := by
      rw [← List.length_append,List.take_append_drop]
    rw [passes]
    dsimp only
    rw [ex,ey]
    obtain ⟨ez,hz⟩ := mergeRecords_spec le w ((xs.take k).mergeSort le) ((xs.drop k).mergeSort le)
    refine ⟨ez.trans (splitMerge le xs),?_⟩
    rw [(List.mergeSort_perm _ _).length_eq,(List.mergeSort_perm _ _).length_eq,hl] at hz
    rw [Nat.add_assoc (xs.length*_)]
    apply (Nat.add_le_add (Nat.add_le_add_left (Nat.add_le_add hx hy) _) hz).trans
    rw [← Nat.add_mul,hl]
    exact le_of_eq (by ring)

def sortRecords (xs : List α) := passes le w (Nat.clog 2 xs.length) xs

theorem sortRecords_spec (xs : List α)
    (trans : ∀ a b c, le a b → le b c → le a c)
    (total : ∀ a b, le a b || le b a) :
    let z := sortRecords le w xs
    z.value.Perm xs ∧ z.value.Pairwise (fun a b => le a b = true) ∧
      z.work ≤ xs.length*((5*Nat.clog 2 xs.length+1)*(w+1)) := by
  obtain ⟨he,hw⟩ := passes_spec le w _ xs (Nat.le_pow_clog (by decide) _)
  exact ⟨he.symm ▸ List.mergeSort_perm _ _,he.symm ▸ List.pairwise_mergeSort trans total xs,hw⟩

end QLDPCEncoding.BitListing
