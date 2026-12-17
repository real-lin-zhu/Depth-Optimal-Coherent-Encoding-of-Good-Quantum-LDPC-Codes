import QLDPCEncoding.SeedRounds

namespace QLDPCEncoding.FreeSeed.Arithmetic
open SeedEnumeration ExpandingTowerLevel

/-- Stop when the two duplicate-free lists have the same length.
The final round is charged as well. -/
def run (s : ℕ) (v xs : List Record) (spent : ℕ) : Option (Counted (List Record)) :=
  let next := round s v xs
  let cost := spent + next.work + (xs.length + next.value.length + 1)
  if xs.length = next.value.length then some ⟨xs,cost⟩
  else run s v next.value cost
partial_fixpoint

def stepBudget (n r : ℕ) := roundBudget n r (Nat.log 2 n + 2) + (n+n+1)

variable {s : ℕ} [DecidableEq (seed s)]

theorem run_correct (hs : 1 ≤ s) (v xs : List (seed s)) (hn : xs.Nodup) (spent : ℕ) :
    let n := Fintype.card (seed s)
    ∃ z, run s (v.map code) (xs.map code) spent = some z ∧
      z.value = (enumerate v xs).value.map code ∧
      z.work ≤ spent + (n - xs.toFinset.card + 1)*stepBudget n v.length := by
  intro n
  let budget := stepBudget n v.length
  let cost := spent + (round s (v.map code) (xs.map code)).work +
    (xs.length+(step v xs).length+1)
  have hn' : (step v xs).Nodup := List.nodup_dedup _
  have hl : xs.length ≤ n := by
    simpa [List.toFinset_card_of_nodup hn] using Finset.card_le_univ xs.toFinset
  have hl' : (step v xs).length ≤ n := by
    simpa [List.toFinset_card_of_nodup hn'] using Finset.card_le_univ (step v xs).toFinset
  have hc : cost ≤ spent + budget := by
    have hw := round_work hs v xs hn
    change (round s _ _).work ≤ roundBudget n v.length (Nat.log 2 n + 2) at hw
    unfold cost budget stepBudget
    omega
  have he : xs.length = (step v xs).length ↔ xs.toFinset = (step v xs).toFinset := by
    rw [← List.toFinset_card_of_nodup hn,← List.toFinset_card_of_nodup hn']
    exact ⟨fun h => Finset.eq_of_subset_of_card_le (subset v xs) h.ge,congrArg Finset.card⟩
  rw [run,enumerate]
  simp only [round_value,expand_correct,List.length_map,he]
  by_cases h : xs.toFinset = (step v xs).toFinset
  · rw [if_pos h,dif_pos h]
    refine ⟨⟨xs.map code,cost⟩,rfl,rfl,hc.trans ?_⟩
    exact Nat.add_le_add_left (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)) _
  · rw [if_neg h,dif_neg h]
    obtain ⟨z,hz,hv,hw⟩ := run_correct hs v (step v xs) hn' cost
    refine ⟨z,hz,hv,hw.trans ?_⟩
    have ht : n - (step v xs).toFinset.card < n - xs.toFinset.card := strict v xs h
    have hu := Nat.mul_le_mul_right budget ht
    rw [Nat.succ_mul (n - xs.toFinset.card)]
    change cost + (n - (step v xs).toFinset.card + 1)*budget ≤ spent + (_ + budget)
    exact (Nat.add_le_add hc hu).trans_eq (by rw [Nat.add_assoc,Nat.add_comm budget])
termination_by Fintype.card (seed s) - xs.toFinset.card
decreasing_by apply strict; assumption

/-- The bound depends polynomially on the seed order and generator
count. The executable receives neither the group order nor a stopping
bound, only the identity and the fixed generator coefficients. -/
theorem seedScan {I : Type} {r : ℕ} (u : I → Γ) (order : Fin r ≃ I)
    (inv : Equiv.Perm I) (hi : ∀ i, u (inv i) = (u i)⁻¹)
    {κ : ℝ} (hk : 0 < κ) (hd : Displacement u κ) (t : ℕ) :
    let m := t+2
    let n := Fintype.card (seed m)
    let v := (List.finRange r).map (fun i => pack m (coefficients (u (order i)).val.val))
    ∃ z, run m v [pack m (coefficients 1)] 0 = some z ∧
      z.value.Nodup ∧ (∀ x, x ∈ z.value ↔ ∃ g : seed m, code g = x) ∧
      z.value.length = n ∧ z.work ≤ n * stepBudget n r := by
  classical
  intro m n v
  let a := (List.finRange r).map fun i => project m (u (order i))
  have hv : a.map code = v := by simp [a,v,Function.comp_def,code_project]
  have ha : a.length = r := by simp [a]
  obtain ⟨z,hz,hval,hw⟩ := run_correct (show 1 ≤ m by unfold m; omega) a [1] (by simp) 0
  rw [hv,List.map_singleton,code_one] at hz
  obtain ⟨xs,hx,hn,hmem,hl⟩ := search_seed u order inv hi hk hd t
  have he := search_correct a [1]
  rw [hv,List.map_singleton,code_one,← hval] at he
  have heq : z.value = xs := Option.some.inj (he.symm.trans hx)
  refine ⟨z,hz,?_,?_,?_,?_⟩
  · rwa [heq]
  · rw [heq]; exact hmem
  · rw [heq]; exact hl
  · have hc : n - 1 + 1 = n := Nat.sub_add_cancel Fintype.card_pos
    simpa [ha,n,Nat.sub_add_cancel (Fintype.card_pos (α := seed m))] using hw

end QLDPCEncoding.FreeSeed.Arithmetic
