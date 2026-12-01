import QLDPCEncoding.SparseLoadPacking

/-!
# Balanced consecutive bins of ordered blocks

Assign a block by its starting prefix weight. Each positive-weight
bin spans at most one average bin weight between its first and last
block starts, plus the length of the final block.
-/

namespace QLDPCEncoding

noncomputable section

variable {N : ℕ}

private def blockPrefix (weight : Fin N → ℕ) (k : ℕ) : ℕ :=
  ∑ j ∈ Finset.univ.filter (fun j : Fin N => j.val < k), weight j

private theorem blockPrefix_mono (weight : Fin N → ℕ) : Monotone (blockPrefix weight) := by
  intro a b hab
  apply Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => Nat.zero_le _)
  intro i hi
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2.trans_le hab⟩

private theorem blockPrefix_succ (weight : Fin N → ℕ) (k : Fin N) :
    blockPrefix weight (k.val + 1) = blockPrefix weight k.val + weight k := by
  have hs : (Finset.univ.filter fun j : Fin N => j.val < k.val + 1) =
      insert k (Finset.univ.filter fun j : Fin N => j.val < k.val) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
    exact ⟨fun hj => by
      by_cases h : j.val = k.val
      · exact Or.inl (Fin.ext h)
      · exact Or.inr (by omega),
      fun hj => by rcases hj with rfl | h <;> omega⟩
  unfold blockPrefix
  rw [hs, Finset.sum_insert (by simp), Nat.add_comm]

private theorem blockPrefix_le_total (weight : Fin N → ℕ) (k : ℕ) :
    blockPrefix weight k ≤ ∑ j, weight j :=
  Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => Nat.zero_le _)

private theorem blockInterval_weight_add_prefix (weight : Fin N → ℕ) (lo hi : ℕ) (hle : lo ≤ hi) :
    (∑ j ∈ Finset.univ.filter (fun j : Fin N => lo ≤ j.val ∧ j.val < hi), weight j) +
      blockPrefix weight lo = blockPrefix weight hi := by
  let upto := Finset.univ.filter fun j : Fin N => j.val < hi
  have hpart := Finset.sum_filter_add_sum_filter_not upto (fun j => j.val < lo) weight
  have hlo : upto.filter (fun j => j.val < lo) = Finset.univ.filter (fun j : Fin N => j.val < lo) := by
    ext j
    simp only [upto, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨And.right, fun h => ⟨h.trans_le hle, h⟩⟩
  have hhi : upto.filter (fun j => ¬j.val < lo) =
      Finset.univ.filter (fun j : Fin N => lo ≤ j.val ∧ j.val < hi) := by
    ext j
    simp [upto, and_comm]
  rw [hlo, hhi, Nat.add_comm] at hpart
  exact hpart

/-- Ordered blocks of maximum weight `a` fit in `L` consecutive
bins of weight at most `q / L + a`. Empty bins are allowed. -/
theorem exists_consecutive_balanced_bins (weight : Fin N → ℕ) (q L a : ℕ)
    (hL : 0 < L) (hLq : L ≤ q) (hq : (∑ j, weight j) ≤ q) (ha : ∀ j, weight j ≤ a) :
    ∃ tag : Fin N → Fin L, Monotone tag ∧
      ∀ b, (∑ j ∈ Finset.univ.filter (fun j => tag j = b), weight j) ≤ q / L + a := by
  classical
  let raw (j : Fin N) := (L * blockPrefix weight j.val) / q
  let tag (j : Fin N) : Fin L := ⟨min (L - 1) (raw j), (min_le_left _ _).trans_lt (by omega)⟩
  have hqpos : 0 < q := hL.trans_le hLq
  have htag (j : Fin N) (hj : 0 < weight j) : (tag j).val = raw j := by
    have hp := (blockPrefix_le_total weight (j.val + 1)).trans hq
    rw [blockPrefix_succ] at hp
    have hf : blockPrefix weight j.val < q := by omega
    have hr : raw j < L := (Nat.div_lt_iff_lt_mul hqpos).mpr (by
      simpa only [Nat.mul_comm] using Nat.mul_lt_mul_of_pos_left hf hL)
    exact min_eq_right (by omega)
  refine ⟨tag, ?_, ?_⟩
  · intro i j hij
    change min (L - 1) (raw i) ≤ min (L - 1) (raw j)
    apply min_le_min_left
    exact Nat.div_le_div_right (Nat.mul_le_mul_left _ (blockPrefix_mono weight (show i.val ≤ j.val from hij)))
  · intro b
    let whole := Finset.univ.filter fun j => tag j = b
    let members := whole.filter fun j => 0 < weight j
    have hsum : (∑ j ∈ whole, weight j) = ∑ j ∈ members, weight j := by
      symm
      apply Finset.sum_subset (Finset.filter_subset _ _)
      intro j hj hn
      have hh : ¬0 < weight j := fun h => hn (Finset.mem_filter.mpr ⟨hj, h⟩)
      omega
    change (∑ j ∈ whole, weight j) ≤ _
    rw [hsum]
    by_cases hmem : members.Nonempty
    · let first := members.min' hmem
      let last := members.max' hmem
      have hfirst : first ∈ members := Finset.min'_mem _ _
      have hlast : last ∈ members := Finset.max'_mem _ _
      have hl : first ≤ last := Finset.min'_le _ _ hlast
      have hft : tag first = b := (Finset.mem_filter.mp (Finset.mem_filter.mp hfirst).1).2
      have hlt : tag last = b := (Finset.mem_filter.mp (Finset.mem_filter.mp hlast).1).2
      have hfRaw : raw first = b.val := (htag first (Finset.mem_filter.mp hfirst).2).symm.trans (congrArg Fin.val hft)
      have hlRaw : raw last = b.val := (htag last (Finset.mem_filter.mp hlast).2).symm.trans (congrArg Fin.val hlt)
      have hfEq := Nat.mod_add_div (L * blockPrefix weight first.val) q
      have hlEq := Nat.mod_add_div (L * blockPrefix weight last.val) q
      change (L * blockPrefix weight first.val) % q + q * raw first = _ at hfEq
      change (L * blockPrefix weight last.val) % q + q * raw last = _ at hlEq
      rw [hfRaw] at hfEq
      rw [hlRaw] at hlEq
      have hmod := Nat.mod_lt (L * blockPrefix weight last.val) hqpos
      have hwidth : blockPrefix weight last.val - blockPrefix weight first.val ≤ q / L := by
        apply (Nat.le_div_iff_mul_le hL).mpr
        rw [Nat.mul_comm, Nat.mul_sub_left_distrib]
        omega
      let interval := Finset.univ.filter (fun j : Fin N => first.val ≤ j.val ∧ j.val < last.val + 1)
      have hsubset : members ⊆ interval := by
        intro j hj
        have hle₁ : first.val ≤ j.val := Finset.min'_le _ _ hj
        have hle₂ : j.val ≤ last.val := Finset.le_max' _ _ hj
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hle₁, Nat.lt_succ_of_le hle₂⟩
      have hi : (∑ j ∈ members, weight j) ≤ ∑ j ∈ interval, weight j :=
        Finset.sum_le_sum_of_subset_of_nonneg hsubset (fun _ _ _ => Nat.zero_le _)
      have hp := blockInterval_weight_add_prefix weight first.val (last.val + 1) (by exact (show first.val ≤ last.val from hl).trans (Nat.le_succ _))
      change (∑ j ∈ interval, weight j) + blockPrefix weight first.val = _ at hp
      rw [blockPrefix_succ] at hp
      have hmono := blockPrefix_mono weight (show first.val ≤ last.val from hl)
      have hlast' := ha last
      omega
    · simp [Finset.not_nonempty_iff_eq_empty.mp hmem]

end

end QLDPCEncoding
