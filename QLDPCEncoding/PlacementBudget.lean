import QLDPCEncoding.BatchGates
import Mathlib.Tactic.Linarith

namespace QLDPCEncoding.PrefixAllocation

def unitBudget (w size : ℕ) := (20*Nat.clog 2 size+50)*(w+1)

theorem gateBudget_le (w r g size : ℕ) (h : r+g+1 ≤ size) :
    gateBudget w r g ≤ (r+g+1)*unitBudget w size := by
  have hc : Nat.clog 2 (g+(r+1)) ≤ Nat.clog 2 size :=
    Nat.clog_le_of_le_pow (le_trans (by omega : g+(r+1) ≤ size) (Nat.le_pow_clog (by decide) size))
  unfold gateBudget locateBudget BitListing.fetchBudget unitBudget
  have h₁ := Nat.mul_le_mul_right ((g+(r+1))*(w+1)) hc
  nlinarith only [h₁,Nat.zero_le w,Nat.zero_le r,Nat.zero_le g,Nat.zero_le (r*w),Nat.zero_le (g*w)]

def scheduleBudget {K : Type} (w : ℕ) (g : K → ℕ) (ls : List (List K)) :=
  (ls.map fun l => gateBudget w l.length (l.map g).sum).sum

theorem scheduleBudget_le {K : Type} (w : ℕ) (g : K → ℕ) (ls : List (List K))
    (size : ℕ) (h : ls.flatten.length + (ls.flatten.map g).sum + ls.length ≤ size) :
    scheduleBudget w g ls ≤ (ls.flatten.length + (ls.flatten.map g).sum + ls.length)*
      unitBudget w size := by
  induction ls with
  | nil => simp [scheduleBudget]
  | cons l ls ih =>
    simp only [List.flatten_cons,List.length_append,List.map_append,List.sum_append,
      List.length_cons] at h ⊢
    rw [scheduleBudget,List.map_cons,List.sum_cons]
    refine (Nat.add_le_add (gateBudget_le w l.length (l.map g).sum size (by omega))
      (ih (by omega))).trans ?_
    rw [← Nat.add_mul]
    exact Nat.mul_le_mul_right _ (by omega)

end QLDPCEncoding.PrefixAllocation
