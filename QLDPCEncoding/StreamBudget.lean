import QLDPCEncoding.FaceRecords
import QLDPCEncoding.StageEncoder

namespace QLDPCEncoding.AddressLevel
open FastLine BitListing

def streamConstant (r b f a k : ℕ) :=
  let c := encoderConstant r a k
  let j := 2*(r*f)+2*(b*r)
  128*((5+2*j+2*c)+(j*a^2+2*c)*2)

theorem streamArithmetic (r b f a k g gates depth : ℕ)
    (ha : 0 < a) (hg : 0 < g)
    (h₁ : gates ≤ encoderConstant r a k*g*(1+Nat.log 2 g))
    (h₂ : depth ≤ encoderConstant r a k*(1+Nat.log 2 g)) :
    let n := a*(a*g)
    let rows := 2*(r*(f*g))+2*(b*(r*g))
    128*((5+2*rows+2*depth)+(rows*a^2+2*gates)*(1+Nat.clog 2 n)) ≤
      streamConstant r b f a k*n*(1+Nat.log 2 n)^2 := by
  intro n rows
  let c := encoderConstant r a k
  let j := 2*(r*f)+2*(b*r)
  let l := 1+Nat.log 2 n
  have hn : g ≤ n := (Nat.le_mul_of_pos_left g ha).trans (Nat.le_mul_of_pos_left _ ha)
  have hn' : 1 ≤ n := hg.trans_le hn
  have hl : 1 ≤ l := Nat.le_add_right _ _
  have hm : 1+Nat.log 2 g ≤ l := Nat.add_le_add_left (Nat.log_monotone hn) _
  have hcl : 1+Nat.clog 2 n ≤ 2*l := by
    have ht : Nat.clog 2 n ≤ Nat.log 2 n+1 :=
      Nat.clog_le_of_le_pow (Nat.lt_pow_succ_log_self (by decide) n).le
    unfold l
    omega
  have hnl : n ≤ n*l := Nat.le_mul_of_pos_right _ hl
  have hrow : rows ≤ j*(n*l) := by
    rw [show rows = j*g by unfold rows j; ring]
    exact Nat.mul_le_mul_left _ (hn.trans hnl)
  have hgate : gates ≤ c*(n*l) := by
    rw [← mul_assoc]
    exact h₁.trans (Nat.mul_le_mul (Nat.mul_le_mul_left _ hn) hm)
  have hdep : depth ≤ c*(n*l) :=
    h₂.trans (Nat.mul_le_mul_left _ (hm.trans (Nat.le_mul_of_pos_left _ hn')))
  calc
    _ ≤ 128*((5*(n*l)+2*(j*(n*l))+2*(c*(n*l)))+
          (j*(n*l)*a^2+2*(c*(n*l)))*(2*l)) := by
            have h5 : 5 ≤ 5*(n*l) := Nat.le_mul_of_pos_right _ (hn'.trans hnl)
            gcongr
    _ = 128*((5+2*j+2*c)*(n*l)+(j*a^2+2*c)*2*(n*l*l)) := by ring
    _ ≤ 128*((5+2*j+2*c)*(n*l*l)+(j*a^2+2*c)*2*(n*l*l)) := by
      have : n*l ≤ n*l*l := Nat.le_mul_of_pos_right _ hl
      gcongr
    _ = _ := by unfold streamConstant j c l; ring

theorem pivotTotals (r a k g gates depth : ℕ) (x z : Cost)
    (hx : PivotEstimate r a k g x) (hz : PivotEstimate r a k g z)
    (h₁ : gates ≤ 4*a*(x.gates+z.gates)+(a^2+2*a*(2*(r*(a-r)*a)+2*r+a^2))*g)
    (h₂ : depth ≤ 4*a*(x.depth+z.depth)+(1+2*a*(2*(r*(a-r)*a)+2)+2*a^2)) :
    gates ≤ encoderConstant r a k*g*(1+Nat.log 2 g) ∧
    depth ≤ encoderConstant r a k*(1+Nat.log 2 g) := by
  obtain ⟨m,f,_,hm,hf,_,_,gx,dx⟩ := hx
  obtain ⟨n,u,_,hn,hu,_,_,gz,dz⟩ := hz
  let l := 1+Nat.log 2 g
  let v := r*(a-r)*a
  let b := a^2+2*a*(2*v+2*r+a^2)
  let d := 1+2*a*(2*v+2)+2*a^2
  have hl : 0 < l := Nat.add_pos_left (by decide) _
  constructor
  · rw [mul_assoc]
    apply h₁.trans
    rw [mul_assoc] at gx gz
    apply (collectCosts a _ _ (lineConstant r a k) (g*l) _ b
      (gx.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.add_le_add_left (hf.le.trans hm) _))))
      (gz.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.add_le_add_left (hu.le.trans hn) _))))
      (Nat.mul_le_mul_left b (Nat.le_mul_of_pos_right _ hl))).trans
    exact Nat.mul_le_mul_right _ (Nat.le_add_right _ _)
  · apply h₂.trans
    apply (collectCosts a _ _ (lineConstant r a k) l _ d
      (dx.trans (Nat.mul_le_mul_left _ (Nat.add_le_add_left hm _)))
      (dz.trans (Nat.mul_le_mul_left _ (Nat.add_le_add_left hn _)))
      (Nat.le_mul_of_pos_right _ hl)).trans
    exact Nat.mul_le_mul_right _ (Nat.add_le_add_right (Nat.le_add_right _ _) _)

end QLDPCEncoding.AddressLevel
