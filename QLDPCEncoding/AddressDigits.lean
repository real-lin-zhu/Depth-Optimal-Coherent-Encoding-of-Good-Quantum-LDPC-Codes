import QLDPCEncoding.MaskCounter
import QLDPCEncoding.PhysicalListing

namespace QLDPCEncoding.BinaryAddress
open TailEvaluation

def plus : List Bool → List Bool → Bool → Counted (List Bool)
  | x::xs,y::ys,c =>
    let bit := (x ^^ y) ^^ c
    let next := plus xs ys ((x && y) || (c && (x || y)))
    ⟨bit::next.value,8+next.work⟩
  | _,_,_ => ⟨[],1⟩

theorem plus_spec (d x y : ℕ) (c : Bool) :
    let z := plus (digits d x) (digits d y) c
    z.value = digits d (x+y+c.toNat) ∧ z.work = 8*d+1 := by
  induction d generalizing x y c with
  | zero => exact ⟨rfl,rfl⟩
  | succ d ih =>
    let a := decide (x%2 = 1)
    let b := decide (y%2 = 1)
    let carry := (a && b) || (c && (a || b))
    have aux : ((a ^^ b) ^^ c) = decide ((x+y+c.toNat)%2 = 1) ∧
        x/2+y/2+carry.toNat = (x+y+c.toNat)/2 := by
      unfold carry a b
      cases c <;> by_cases hx : x%2 = 1 <;> by_cases hy : y%2 = 1 <;>
        simp [hx,hy] <;> omega
    obtain ⟨he,hw⟩ := ih (x/2) (y/2) carry
    simp only [digits,plus]
    rw [he,hw,aux.1,aux.2]
    exact ⟨rfl,by omega⟩

theorem digitLength (d n : ℕ) : (digits d n).length = d := by
  induction d generalizing n with
  | zero => rfl
  | succ d ih => simp [digits,ih]

theorem takeDigits {d k : ℕ} (h : k ≤ d) (x : ℕ) :
    (digits d x).take k = digits k x := by
  induction k generalizing d x with
  | zero => simp [digits]
  | succ k ih =>
    cases d with
    | zero => omega
    | succ d => simp [digits,ih (by omega : k ≤ d)]

def times (d : ℕ) (ys : List Bool) : List Bool → Counted (List Bool)
  | [] => ⟨List.replicate d false,d+1⟩
  | a::xs =>
    let p := times d ys xs
    let twice := (false::p.value).take d
    let z := if a then plus twice ys false else pure twice
    ⟨z.value,p.work + (d+3) + z.work⟩

theorem times_spec (k d x y : ℕ) (hx : x < 2^k) :
    let z := times d (digits d y) (digits k x)
    z.value = digits d (x*y) ∧ z.work ≤ d+1+k*(9*d+4) := by
  induction k generalizing x with
  | zero =>
    have h : x = 0 := by simpa using hx
    subst x
    simp only [digits,times,zero_mul,add_zero,le_refl,and_true]
    clear hx
    induction d with
    | zero => rfl
    | succ d ih => simp [digits,List.replicate_succ,ih]
  | succ k ih =>
    rw [pow_succ] at hx
    obtain ⟨e,h⟩ := ih (x/2) (by omega)
    have sh : (false::digits d (x/2*y)).take d = digits d (2*(x/2*y)) := by
      have he : digits (d+1) (2*(x/2*y)) = false::digits d (x/2*y) := by simp [digits]
      rw [← he,takeDigits (by omega)]
    simp only [digits,times,e,sh]
    split
    · rename_i hx'
      have hx1 := of_decide_eq_true hx'
      obtain ⟨a,b⟩ := plus_spec d (2*(x/2*y)) y false
      have he : 2*(x/2*y)+y+false.toNat = x*y := by
        have ha : 2*(x/2)+1 = x := by omega
        simpa [add_mul,mul_assoc] using congrArg (· * y) ha
      rw [a,b,he,Nat.succ_mul k (9*d+4)]
      exact ⟨rfl,by omega⟩
    · rename_i hx'
      have he : 2*(x/2) = x := by simp at hx'; omega
      simp only [Counted.pure_value,Counted.pure_work,← Nat.mul_assoc,he,Nat.succ_mul k (9*d+4)]
      exact ⟨trivial,by omega⟩

end QLDPCEncoding.BinaryAddress
