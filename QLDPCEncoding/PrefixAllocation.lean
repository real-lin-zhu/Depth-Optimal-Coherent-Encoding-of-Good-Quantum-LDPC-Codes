import QLDPCEncoding.Counted
import Mathlib.Data.Fintype.Card
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

namespace QLDPCEncoding.PrefixAllocation
variable {K : Type} [DecidableEq K] (sizes : K → ℕ)

def total (xs : List K) := (xs.map sizes).sum

def offset (k : K) : List K → ℕ
  | [] => 0
  | x::xs => if x = k then 0 else sizes x + offset k xs

/-- A single traversal writes one starting position per root. -/
def starts (base : ℕ) : List K → Counted (List (K × ℕ))
  | [] => ⟨[],1⟩
  | k::ks =>
    let z := starts (base+sizes k) ks
    ⟨(k,base)::z.value,z.work+4⟩

theorem starts_spec (xs : List K) (base : ℕ) (hn : xs.Nodup) :
    (starts sizes base xs).value = xs.map (fun k => (k,base+offset sizes k xs)) ∧
    (starts sizes base xs).work = 1+4*xs.length := by
  induction xs generalizing base with
  | nil => simp [starts]
  | cons x xs ih =>
    obtain ⟨hx,ht⟩ := List.nodup_cons.mp hn
    obtain ⟨e,h⟩ := ih (base+sizes x) ht
    simp only [starts,e,h,List.map_cons,List.length_cons,Nat.mul_succ,add_assoc,
      offset,if_true,add_zero,List.cons.injEq,true_and,and_true]
    apply List.map_congr_left
    intro k hk
    have he : x ≠ k := by rintro rfl; contradiction
    simp [he,add_assoc]

theorem fits (xs : List K) {k : K} (hk : k ∈ xs) :
    offset sizes k xs + sizes k ≤ total sizes xs := by
  induction xs with
  | nil => contradiction
  | cons x xs ih =>
    rw [offset,total,List.map_cons,List.sum_cons]
    split
    · subst x; omega
    · have h := ih ((List.mem_cons.mp hk).resolve_left (Ne.symm ‹x ≠ k›))
      unfold total at h
      omega

theorem separated (xs : List K) {i j : K} (hi : i ∈ xs) (hj : j ∈ xs) (hne : i ≠ j) :
    offset sizes i xs + sizes i ≤ offset sizes j xs ∨
      offset sizes j xs + sizes j ≤ offset sizes i xs := by
  induction xs with
  | nil => contradiction
  | cons x xs ih =>
    rw [offset,offset]
    by_cases h : x = i
    · subst x; simp [hne]
    by_cases g : x = j
    · subst x; simp [h]
    have := ih ((List.mem_cons.mp hi).resolve_left (Ne.symm h))
      ((List.mem_cons.mp hj).resolve_left (Ne.symm g))
    simp only [if_neg h,if_neg g]
    omega

def reserve {W : K → Type} {n : ℕ} (ord : ∀ k, W k ≃ Fin (sizes k))
    (xs : List K) (ha : ∀ i, i ∈ xs) (h : total sizes xs ≤ n) :
    (Σ k, W k) ↪ Fin n where
  toFun p := ⟨offset sizes p.1 xs + (ord p.1 p.2).val,
    (Nat.add_lt_add_left (ord p.1 p.2).isLt _).trans_le ((fits sizes xs (ha _)).trans h)⟩
  inj' := by
    rintro ⟨i,x⟩ ⟨j,y⟩ he
    have e := congrArg Fin.val he
    change offset sizes i xs + (ord i x).val = offset sizes j xs + (ord j y).val at e
    by_cases h : i = j
    · subst j
      rw [(ord i).injective (Fin.ext (Nat.add_left_cancel e))]
    · have := separated sizes xs (ha i) (ha j) h
      omega

end QLDPCEncoding.PrefixAllocation
