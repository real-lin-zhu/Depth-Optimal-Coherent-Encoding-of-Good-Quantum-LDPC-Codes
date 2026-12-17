import QLDPCEncoding.TailEvaluation

namespace QLDPCEncoding.TailEvaluation
open Finset Polynomial
noncomputable section
variable {I : Type} [DecidableEq I]

def ranked (v : Bits (Finset I)) (s : Finset I) : Polynomial Bit :=
  ∑ t ∈ s.powerset, monomial t.card (v t)

private theorem intermediate (s t : Finset I) (ht : t ⊆ s) (p : Polynomial Bit) :
    (∑ u ∈ s.powerset, if t ⊆ u then p else 0) = if t = s then p else 0 := by
  have he : s.powerset.filter (t ⊆ ·) = Icc t s := by
    ext; simp [and_comm]
  rw [← sum_filter,he,sum_const,card_Icc_finset ht]
  by_cases h : t = s
  · simp [h]
  have hc := card_lt_card (show t ⊂ s from ⟨ht, fun h' => h (Subset.antisymm ht h')⟩)
  rw [if_neg h,show s.card - t.card = (s.card - t.card - 1) + 1 by omega,
    pow_succ,mul_smul,two_smul,binary_add_self,smul_zero]

private theorem productAt (v w : Bits (Finset I)) (s u : Finset I) (hu : u ⊆ s) :
    ranked v u * ranked w u =
      ∑ a ∈ s.powerset, ∑ b ∈ s.powerset,
        if a ∪ b ⊆ u then monomial (a.card + b.card) (v a * w b) else 0 := by
  have h : s.powerset.filter (· ⊆ u) = u.powerset := by
    ext t
    simp only [mem_filter,mem_powerset]
    exact ⟨And.right,fun h => ⟨h.trans hu,h⟩⟩
  unfold ranked
  rw [← h,sum_mul]
  simp only [mul_sum,sum_filter,union_subset_iff]
  apply sum_congr rfl
  intro a _
  by_cases ha : a ⊆ u <;> simp [ha,monomial_mul_monomial]

theorem rankedProduct (v w : Bits (Finset I)) (s : Finset I) :
    (∑ u ∈ s.powerset, ranked v u * ranked w u).coeff s.card =
      ∑ a ∈ s.powerset, v a * w (s \ a) := by
  rw [sum_congr rfl (fun u hu => productAt v w s u (mem_powerset.mp hu)),sum_comm,finsetSum_coeff]
  apply sum_congr rfl
  intro a ha
  have has := mem_powerset.mp ha
  rw [sum_comm,finsetSum_coeff,sum_eq_single (s \ a)]
  · rw [intermediate _ _ (union_subset has sdiff_subset),if_pos (union_sdiff_of_subset has),
      coeff_monomial]
    simp [card_sdiff_of_subset has, Nat.add_sub_of_le (card_le_card has)]
  · intro b hb hne
    rw [intermediate _ _ (union_subset has (mem_powerset.mp hb))]
    split
    · rename_i he
      rw [coeff_monomial]
      split
      · rename_i hc
        have hd := card_union_add_card_inter a b
        rw [he] at hd
        have hi := card_eq_zero.mp (show (a ∩ b).card = 0 by omega)
        have heq : b = s \ a := by
          rw [← he]
          ext i
          have hn : ¬(i ∈ a ∧ i ∈ b) := by
            rw [← mem_inter,hi]; simp
          simp only [mem_sdiff,mem_union]
          tauto
        exact (hne heq).elim
      · rfl
    · exact coeff_zero _
  · intro h
    exact (h (mem_powerset.mpr sdiff_subset)).elim

theorem highEntry [Fintype I] (v : Bits (Finset I)) (s t : Finset I) :
    (if t ⊆ s then v (s \ t) else 0) =
      (if sᶜ ⊆ tᶜ then v (tᶜ \ sᶜ) else 0) := by
  have h : tᶜ \ sᶜ = s \ t := by ext i; simp [and_comm]
  simp only [h,compl_le_compl_iff_le]

end
end QLDPCEncoding.TailEvaluation
