import QLDPCEncoding.ColumnTransform

namespace QLDPCEncoding.InverseListing
open BitListing

def columnWidth (r q m : ℕ) :=
  Nat.clog 2 ((r*q)*(r*q)*2^m+r*(r*(2^m*q)))+1

theorem columnWidth_le {r q m : ℕ} (hr : r ≤ m) (hq : q ≤ m) :
    columnWidth r q m ≤ 5*m+2 := by
  have h : m ≤ 2^m := (Nat.lt_two_pow_self).le
  have u := hr.trans h
  have v := hq.trans h
  unfold columnWidth
  suffices (r*q)*(r*q)*2^m+r*(r*(2^m*q)) ≤ 2^(5*m+1) from
    Nat.add_le_add_right (Nat.clog_le_of_le_pow this) 1
  rw [pow_succ,mul_two]
  apply Nat.add_le_add
  · calc
      _ ≤ (2^m*2^m)*(2^m*2^m)*2^m := by gcongr
      _ = _ := by simp only [← pow_add]; ring_nf
  · calc
      _ ≤ 2^m*(2^m*(2^m*2^m)) := by gcongr
      _ = 2^(4*m) := by simp only [← pow_add]; ring_nf
      _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)

theorem columnBudget_le {r q m : ℕ} (hr : r ≤ m) (hq : q ≤ m) :
    prepareBudget (columnWidth r q m) (r*q) m (r*(r*(2^m*q))) ≤
      1000*(2^m*q)*(1+m)^5 := by
  let g := 2^m*q
  let s := r*(r*g)
  let t := (r*q)*(r*q)*2^m
  let l := 1+m
  have hw : columnWidth r q m ≤ 5*l := (columnWidth_le hr hq).trans (by unfold l; omega)
  have hc : Nat.clog 2 (t+s) ≤ 5*l := (Nat.le_succ _).trans hw
  have ht : t ≤ g*l^3 := by
    rw [show t = g*r*r*q by unfold g t;ring,show g*l^3 = g*l*l*l by ring]
    have hl : m ≤ l := Nat.le_add_left _ _
    exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ (hr.trans hl))
      (hr.trans hl)) (hq.trans hl)
  have hs : s ≤ g*l^3 := by
    have hl : m ≤ l := Nat.le_add_left _ _
    rw [show s = g*r*r by unfold s;ring,show g*l^3 = g*l*l*l by ring]
    exact (Nat.mul_le_mul (Nat.mul_le_mul_left g (hr.trans hl)) (hr.trans hl)).trans
      (Nat.le_mul_of_pos_right _ (by unfold l;omega))
  have hb : 1 ≤ l := Nat.le_add_right _ _
  have h1 : 10*Nat.clog 2 (t+s)+10 ≤ 60*l := by omega
  have h2 : columnWidth r q m+1 ≤ 6*l := by omega
  have h3 : 6*columnWidth r q m+6 ≤ 36*l := by omega
  have h4 : 1+4*m ≤ 5*l := by unfold l;omega
  unfold prepareBudget gatherBudget fetchBudget
  rw [show r*q*(r*q)*((1+4*m)*2^m) = t*(1+4*m) by unfold t;ring]
  refine (Nat.add_le_add (Nat.add_le_add
    (Nat.mul_le_mul (Nat.add_le_add ht hs) (Nat.mul_le_mul h1 h2))
    (Nat.mul_le_mul (Nat.add_le_add hs ht) h3)) (Nat.mul_le_mul ht h4)).trans ?_
  change _ ≤ 1000*g*l^5
  have hp : g*l^4 ≤ g*l^5 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hb (by decide))
  have hn : 0 ≤ g*l^5 := Nat.zero_le _
  linarith only [hp,hn]

end QLDPCEncoding.InverseListing
