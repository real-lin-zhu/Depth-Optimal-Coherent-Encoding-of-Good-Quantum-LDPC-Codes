import QLDPCEncoding.AddressDigits

namespace QLDPCEncoding.BinaryAddress
open TailEvaluation

/-- Low bit first. The final borrow distinguishes the two cases of a
wire zone test, and the difference is reused in the scratch zone. -/
def subtractBits : List Bool → List Bool → Bool → Counted (Bool × List Bool)
  | a::xs,b::ys,c =>
    let bit := (a ^^ b) ^^ c
    let next := subtractBits xs ys ((!a && (b || c)) || (b && c))
    ⟨(next.value.1,bit::next.value.2),10+next.work⟩
  | _,_,c => ⟨(c,[]),1⟩

theorem subtractBits_spec (w x y : ℕ) (c : Bool) (hx : x < 2^w) (hy : y < 2^w) :
    let z := subtractBits (digits w x) (digits w y) c
    z.value.1 = decide (x < y+c.toNat) ∧
    (y+c.toNat ≤ x → z.value.2 = digits w (x-(y+c.toNat))) ∧ z.work = 10*w+1 := by
  induction w generalizing x y c with
  | zero =>
    rw [pow_zero] at hx hy
    have hx' : x = 0 := by omega
    have hy' : y = 0 := by omega
    cases c <;> simp [digits,subtractBits,hx',hy']
  | succ w ih =>
    rw [pow_succ] at hx hy
    let a := decide (x%2 = 1)
    let b := decide (y%2 = 1)
    let carry := (!a && (b || c)) || (b && c)
    have aux : (x/2 < y/2 + carry.toNat ↔ x < y+c.toNat) ∧
        (y+c.toNat ≤ x →
          ((a ^^ b) ^^ c) = decide ((x-(y+c.toNat))%2 = 1) ∧
          x/2-(y/2+carry.toNat) = (x-(y+c.toNat))/2) := by
      unfold carry a b
      cases c <;> by_cases hx' : x%2 = 1 <;> by_cases hy' : y%2 = 1 <;>
        simp [hx',hy'] <;> omega
    obtain ⟨he,hv,hw⟩ := ih (x/2) (y/2) carry (by omega) (by omega)
    simp only [digits,subtractBits]
    refine ⟨he.trans (by simp [aux.1]),?_,by change 10+_ = _; rw [hw]; omega⟩
    intro h
    exact congrArg₂ List.cons (aux.2 h).1
      ((hv (by have := aux.1; omega)).trans (congrArg (digits w) (aux.2 h).2))

theorem zone_spec (w x n : ℕ) (hx : x < 2^w) (hn : n < 2^w) :
    let z := subtractBits (digits w x) (digits w n) false
    z.value.1 = decide (x < n) ∧
    (n ≤ x → z.value.2 = digits w (x-n)) ∧ z.work = 10*w+1 := by
  simpa using subtractBits_spec w x n false hx hn

end QLDPCEncoding.BinaryAddress
