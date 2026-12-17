import QLDPCEncoding.EncoderSpace
import QLDPCEncoding.LogarithmicRows

namespace QLDPCEncoding.AddressLevel.Recipe
open FastLine AdditiveFFT Polynomial

theorem routingWidth_bound {q n g c d : ℕ} (hq : q ≤ n)
    (hg : g ≤ n*(c*(1+Nat.log 2 n)^d)) :
    let m := Nat.log 2 n
    routingWidth q (g+n) ≤ (m+1)*(m+1)+m+3+(m+1+c+m*d) := by
  intro m
  have hn : n ≤ 2^(m+1) := (Nat.lt_pow_succ_log_self (by decide) n).le
  have hm : 1+m ≤ 2^m := by rw [add_comm]; exact Nat.lt_two_pow_self
  have hc : c+1 ≤ 2^c := Nat.lt_two_pow_self
  have ht : g+n ≤ 2^(m+1+c+m*d) := by
    calc
      _ ≤ n*(c*(1+m)^d)+n := Nat.add_le_add_right hg _
      _ ≤ n*((c+1)*(1+m)^d) := by
        rw [add_mul,one_mul,mul_add]
        exact Nat.add_le_add_left (Nat.le_mul_of_pos_right _ (by positivity)) _
      _ ≤ 2^(m+1)*(2^c*(2^m)^d) :=
        Nat.mul_le_mul hn (Nat.mul_le_mul hc (Nat.pow_le_pow_left hm d))
      _ = _ := by rw [pow_add _ (m+1+c),pow_add _ (m+1) c,pow_mul,mul_assoc]
  have hj : Nat.log 2 q ≤ m := Nat.log_monotone hq
  unfold routingWidth
  apply Nat.add_le_add _ (Nat.clog_le_of_le_pow ht)
  gcongr

private theorem routing_linear (h r a c d n q g l : ℕ)
    (hn : 0 < n) (hq : q ≤ n) (hg : g+l ≤ n*(c*(1+Nat.log 2 n)^d)) :
    let m := Nat.log 2 n
    let t := c*(1+m)^d
    let w := (m+1)*(m+1)+m+3+(m+1+c+m*d)
    let z := (directoryRate h m+10)*(1+r+1)
    PivotPattern.routingBound n a g l (routingWidth q (n*(c*(1+Nat.log 2 n)^d)+n)) (directoryBound h r q n) ≤
      n*(2*(64*a*(1+1+t+z)*(1+w)^2)+(1+t)*(12*w+12)) := by
  intro m t w z
  have hw : routingWidth q (n*(c*(1+Nat.log 2 n)^d)+n) ≤ w := routingWidth_bound (c := c) (d := d) hq le_rfl
  have hj : directoryRate h (Nat.log 2 q) ≤ directoryRate h m := by
    have hm : Nat.log 2 q ≤ m := Nat.log_monotone hq
    unfold directoryRate kernelRate forestRate treeRate
    gcongr
  have hd : directoryBound h r q n ≤ n*z := by
    unfold directoryBound
    apply (Nat.mul_le_mul (Nat.add_le_add_right hj 10)
      (Nat.add_le_add_right (Nat.add_le_add hn (Nat.mul_le_mul_left r hq)) n)).trans_eq
    unfold z
    ring
  have hx : 1+n+g+l+directoryBound h r q n ≤ n*(1+1+t+z) := by
    rw [mul_add,mul_add,mul_add,mul_one]
    change g+l ≤ n*t at hg
    omega
  have hy : 1+l+g ≤ n*(1+t) := by
    rw [mul_add,mul_one]
    change g+l ≤ n*t at hg
    omega
  unfold PivotPattern.routingBound
  calc
    _ ≤ 2*(64*a*(n*(1+1+t+z))*(1+w)^2)+(n*(1+t))*(12*w+12) := by
      gcongr
    _ = _ := by ring

/-- For fixed local parameters the two physical routing passes are quasilinear
in the number of faces whenever the layer and gate counts are quasilinear. -/
theorem routing_scale (h r a c d : ℕ) :
    ∃ K e : ℕ, ∀ n q g l : ℕ, 0 < n → q ≤ n → g+l ≤ n*(c*(1+Nat.log 2 n)^d) →
    PivotPattern.routingBound n a g l (routingWidth q (n*(c*(1+Nat.log 2 n)^d)+n)) (directoryBound h r q n) ≤
      K*n*(1+Nat.log 2 n)^e := by
  let t : Polynomial ℕ := C c*(1+Polynomial.X)^d
  let w : Polynomial ℕ := (Polynomial.X+1)*(Polynomial.X+1)+Polynomial.X+C 3+(Polynomial.X+1+C c+Polynomial.X*C d)
  let f : Polynomial ℕ := ((C 300+C 260*Polynomial.X)*(Polynomial.X+1)+C 100)*(Polynomial.X+1)
  let z : Polynomial ℕ := (C (11^h)*((C 20*(C 2*f+C 1000)+C 512)*(Polynomial.X+C 6))+C 10)*C (1+r+1)
  let p : Polynomial ℕ := C 2*(C (64*a)*(1+1+t+z)*(1+w)^2)+(1+t)*(C 12*w+C 12)
  refine ⟨p.eval 1,p.natDegree,?_⟩
  intro n q g l hn hq hg
  rw [mul_comm _ n,mul_assoc]
  apply le_trans _ (Nat.mul_le_mul_left n (evalPowerBound p (le_refl (Nat.log 2 n))))
  simp only [p,t,w,f,z,eval_add,eval_mul,eval_pow,eval_C,eval_one,eval_X]
  exact routing_linear h r a c d n q g l hn hq hg

end QLDPCEncoding.AddressLevel.Recipe
