import QLDPCEncoding.KeyOutput
import QLDPCEncoding.RoutingScale

namespace QLDPCEncoding.AddressLevel.Recipe
open FastLine AdditiveFFT Polynomial

private theorem key_linear (h c d n q g l : ℕ)
    (hp : 0 < q) (hq : q ≤ n) (hs : g+l ≤ n*(c*(1+Nat.log 2 n)^d)) :
    let m := Nat.log 2 n
    let t := c*(1+m)^d
    let w := (m+1)*(m+1)+16*(m+1)+10+(m+1+c+m*d+1)
    2*callBudget h q g l ≤ n*(2*(h*(3*((2+2*t)*(64*(w+1)^2))))) := by
  intro m t w
  have hg := (Nat.le_add_right g l).trans hs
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
  have he := (Nat.pow_log_le_self 2 (Nat.ne_of_gt hp)).trans hq
  have hw : passWidth (Nat.log 2 q) g ≤ w := by
    apply Nat.add_le_add _ (Nat.clog_le_of_le_pow _)
    · gcongr
    rw [pow_succ]
    omega
  have hb : 1+l+2*g+2^Nat.log 2 q ≤ n*(2+2*t) := by
    change g+l ≤ n*t at hs
    rw [mul_add,← mul_assoc,mul_comm n 2,mul_assoc]
    omega
  unfold callBudget passBudget
  calc
    _ ≤ 2*(h*(3*((n*(2+2*t))*(64*(w+1)^2)))) := by gcongr
    _ = _ := by ring

theorem key_scale (h c d : ℕ) :
    ∃ K e : ℕ, ∀ n q g l : ℕ, 0 < q → q ≤ n → g+l ≤ n*(c*(1+Nat.log 2 n)^d) →
      2*callBudget h q g l ≤ K*n*(1+Nat.log 2 n)^e := by
  let t : Polynomial ℕ := C c*(1+Polynomial.X)^d
  let w : Polynomial ℕ := (Polynomial.X+1)*(Polynomial.X+1)+C 16*(Polynomial.X+1)+C 10+(Polynomial.X+1+C c+Polynomial.X*C d+1)
  let p : Polynomial ℕ := C 2*(C h*(C 3*((C 2+C 2*t)*(C 64*(w+1)^2))))
  refine ⟨p.eval 1,p.natDegree,?_⟩
  intro n q g l hn hq hg
  rw [mul_comm _ n,mul_assoc]
  apply le_trans _ (Nat.mul_le_mul_left n (evalPowerBound p (le_refl (Nat.log 2 n))))
  simp only [p,t,w,eval_add,eval_mul,eval_pow,eval_C,eval_one,eval_X]
  exact key_linear h c d n q g l hn hq hg

theorem priced_key_scale {A : Type} (R : Recipe A) (hh : 0 < R.height) (c d : ℕ) :
    ∃ K e : ℕ, ∀ (t : ℕ) (B : AddressLevel A) (hr : R.run t = some B),
      R.Bounded t B → ∀ n g l, 0 < B.n → B.n ≤ n → g+l ≤ n*(c*(1+Nat.log 2 n)^d) →
      2*(((issuedMeter hr).bound+1)*callBudget (R.height+1) B.n g l) ≤
        K*n*(1+Nat.log 2 n)^e := by
  obtain ⟨p,hp⟩ := R.boundedPolynomial
  obtain ⟨L,j,hl⟩ := key_scale (R.height+1) c d
  let f : Polynomial ℕ := p+1
  refine ⟨f.eval 1*L,f.natDegree+j,?_⟩
  intro t B hr hb n g l hn hq hg
  obtain ⟨Z,hz,_,hw⟩ := hp t B hb
  obtain ⟨Y,hy,_,hs,_⟩ := hb
  rw [hz] at hy
  cases hy
  have hu : Z.scale ≤ Nat.log 2 n := Nat.le_log_of_pow_le (by decide) ((hs hh).trans hq)
  have hf : Z.meter.bound+1 ≤ f.eval 1*(1+Nat.log 2 n)^f.natDegree := by
    apply le_trans _ (evalPowerBound f hu)
    simp only [f,eval_add,eval_one]
    omega
  rw [issuedMeter_bound hr hz,mul_left_comm 2]
  apply (Nat.mul_le_mul hf (hl n B.n g l hn hq hg)).trans_eq
  rw [pow_add]
  ring

end QLDPCEncoding.AddressLevel.Recipe
