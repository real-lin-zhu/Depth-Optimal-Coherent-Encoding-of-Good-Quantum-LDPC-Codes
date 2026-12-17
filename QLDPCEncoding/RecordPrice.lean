import QLDPCEncoding.LiftWords
import QLDPCEncoding.RoutingScale

namespace QLDPCEncoding.FastLine.NumericRows

/-- Use a guard bit for the endpoint tests, since a zone boundary may be
one larger than the largest allowed key. -/
def recordPrice (w : ℕ) := 90*(1+(w+1))^2

theorem recordPrice_pos (w : ℕ) : 0 < recordPrice w := by unfold recordPrice; positivity

theorem recordPrice_covers (w n q : ℕ) (a : Shift) (x : NumericRows)
    (hn : 2*n ≤ 2^w) (hq : q ≤ 2^w) (hx : Bounded (2^w) x) :
    let u := writePairs (w+1) (a.run (w+1) n) x.layers
    let v := liftWords (w+1) n q x
    u.value = words (w+1) (rename (a.apply n) x.layers) ∧
    v.value = words (w+1) (lift n q x).layers ∧
    u.work ≤ (emit x).work*recordPrice w ∧ v.work ≤ (emit (lift n q x)).work*recordPrice w := by
  have h : 2^w < 2^(w+1) := Nat.pow_lt_pow_right (by decide) (by omega)
  have h' : Bounded (2^(w+1)) x := fun p hp =>
    ⟨(hx p hp).1.trans h,(hx p hp).2.trans h⟩
  obtain ⟨hu,bu⟩ := shiftRows a n (w+1) x (hn.trans_lt h) h'
  obtain ⟨hv,bv⟩ := liftWords_spec (w+1) n q x (hn.trans_lt h) (hq.trans h.le) h'
  simp only [emit,one_mul]
  refine ⟨hu,hv,bu.trans (Nat.mul_le_mul_left _ ?_),bv⟩
  unfold recordPrice
  ring_nf
  omega

end QLDPCEncoding.FastLine.NumericRows

namespace QLDPCEncoding.AddressLevel.Recipe
open FastLine AdditiveFFT Polynomial

theorem recordPrice_scale (c : ℕ) :
    ∃ K e : ℕ, ∀ n q : ℕ, q ≤ n →
      NumericRows.recordPrice (routingWidth q (n*(c*(1+Nat.log 2 n)^1)+n)) ≤
        K*(1+Nat.log 2 n)^e := by
  let w : Polynomial ℕ := (Polynomial.X+1)*(Polynomial.X+1)+Polynomial.X+C 3+(Polynomial.X+1+C c+Polynomial.X*1)
  let p := C 90*(1+(w+1))^2
  refine ⟨p.eval 1,p.natDegree,?_⟩
  intro n q hq
  apply le_trans _ (evalPowerBound p (le_refl (Nat.log 2 n)))
  simp only [p,w,eval_mul,eval_add,eval_pow,eval_C,eval_one,eval_X,NumericRows.recordPrice]
  have hh := routingWidth_bound (c := c) (d := 1) hq le_rfl
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left
    (Nat.add_le_add_left (Nat.add_le_add_right hh _) _) _)

end QLDPCEncoding.AddressLevel.Recipe
