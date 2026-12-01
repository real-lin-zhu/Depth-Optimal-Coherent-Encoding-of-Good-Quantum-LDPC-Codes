import QLDPCEncoding.AugmentationWords
import Mathlib.Data.Finset.Sort

/-!
# An upper bound on the augmentation length from ordered generators

Over the binary field a repeated letter can be replaced by a word for
its square. Swapping an inverted pair produces a correction from its
commutator. In the cases used here each nonempty term of either correction
has at least the weight of the pair, and equality uses fewer letters.
-/

namespace QLDPCEncoding

noncomputable section

open scoped commutatorElement

variable {ι : Type*}

theorem augmentationWordWeight_eq_sum_toFinset [DecidableEq ι] (weight : ι → ℕ)
    {l : List ι} (hl : l.Nodup) :
    augmentationWordWeight weight l = ∑ i ∈ l.toFinset, weight i := by
  change ((↑l : Multiset ι).map weight).sum = (l.toFinset.val.map weight).sum
  exact congrArg (fun S : Finset ι => (S.val.map weight).sum) (List.toFinset_eq hl)

private theorem weight_le_total_of_sorted [Fintype ι] [LinearOrder ι] (weight : ι → ℕ)
    {l : List ι} (hl : l.Pairwise (· < ·)) :
    augmentationWordWeight weight l ≤ ∑ i, weight i := by
  rw [augmentationWordWeight_eq_sum_toFinset weight (hl.imp fun h => ne_of_lt h)]
  exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)

private theorem exists_adjacent_not_lt [LinearOrder ι] {l : List ι}
    (hl : ¬ l.Pairwise (· < ·)) :
    ∃ (pre : List ι) (a b : ι) (post : List ι), l = pre ++ a :: b :: post ∧ b ≤ a := by
  induction l with
  | nil => exact (hl .nil).elim
  | cons a l ih =>
    by_cases htl : l.Pairwise (· < ·)
    · cases l with
      | nil => exact (hl (by simp)).elim
      | cons b l =>
        have hb : b ≤ a := by
          by_contra h
          apply hl
          refine List.pairwise_cons.mpr ⟨fun c hc => ?_, htl⟩
          rcases List.mem_cons.mp hc with rfl | hc
          · exact lt_of_not_ge h
          · exact (lt_of_not_ge h).trans ((List.pairwise_cons.mp htl).1 _ hc)
        exact ⟨[], a, b, l, rfl, hb⟩
    · obtain ⟨pre, c, d, post, hw, h⟩ := ih htl
      exact ⟨a :: pre, c, d, post, congrArg (a :: ·) hw, h⟩

private def inversions [LinearOrder ι] : List ι → ℕ
  | [] => 0
  | a :: l => l.countP (fun b => decide (b < a)) + inversions l

private theorem inversions_swap [LinearOrder ι] (pre post : List ι) {a b : ι} (h : b < a) :
    inversions (pre ++ a :: b :: post) = inversions (pre ++ b :: a :: post) + 1 := by
  induction pre with
  | nil =>
    simp only [List.nil_append, inversions, List.countP_cons, h, not_lt_of_gt h, decide_true, decide_false,
      Bool.false_eq_true, ↓reduceIte]
    omega
  | cons c pre ih =>
    simp only [List.cons_append, inversions, List.countP_append, List.countP_cons]
    omega

private theorem replacement_weight_and_length (weight : ι → ℕ) {d : ℕ} (hd : 0 < d)
    {l : List ι} (hl : l ≠ []) (hw : ∀ i ∈ l, d ≤ weight i) :
    d ≤ augmentationWordWeight weight l ∧
      (augmentationWordWeight weight l = d → l.length = 1) := by
  cases l with
  | nil => exact (hl rfl).elim
  | cons a l =>
    have ha := hw a List.mem_cons_self
    refine ⟨ha.trans (Nat.le_add_right _ _), ?_⟩
    cases l with
    | nil => simp
    | cons b l =>
      have hb := hw b (by simp)
      simp only [augmentationWordWeight_cons, List.length_cons]
      omega

private theorem sandwich_sum_eq_zero {R : Type*} [Semiring R] {α : Type*}
    (left right : R) (f : α → R) (l : List α)
    (h : ∀ a ∈ l, left * f a * right = 0) : left * (l.map f).sum * right = 0 := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons, mul_add, add_mul, h a List.mem_cons_self,
      ih (fun b hb => h b (List.mem_cons_of_mem a hb)), add_zero]

variable {G : Type*} [Group G] [Finite G] [Fintype ι] [LinearOrder ι]

set_option maxHeartbeats 1000000 in
/-- A word above the total weight of the distinct generators
vanishes. The square and commutator conditions are on group words
before passing to the group algebra. -/
theorem augmentationWord_eq_zero_above_total (hG : IsPGroup 2 G)
    (gen : ι → G) (weight : ι → ℕ) (hpos : ∀ a, 0 < weight a)
    (hmem : ∀ a, augmentationDifference (gen a) ∈ augmentationIdeal G ^ weight a)
    (hsq : ∀ a, ∃ w : List ι, (w.map gen).prod = (gen a) ^ 2 ∧ ∀ i ∈ w, 2 * weight a ≤ weight i)
    (hcomm : ∀ a b, ∃ w : List ι, (w.map gen).prod = ⁅gen a, gen b⁆ ∧
      ∀ i ∈ w, weight a + weight b ≤ weight i)
    (l : List ι) (hl : (∑ i, weight i) < augmentationWordWeight weight l) :
    augmentationWord gen l = 0 := by
  let W := augmentationWordWeight weight
  let V := augmentationWord gen
  let C := Nat.card G
  let T := ∑ i, weight i
  have hzero (d : ℕ) : ∀ (n p : ℕ) (u : List ι), C - W u = d → u.length = n →
      inversions u = p → T < W u → V u = 0 := by
    induction d using Nat.strong_induction_on with
    | h d ihWeight =>
      intro n
      induction n using Nat.strong_induction_on with
      | h n ihLength =>
        intro p
        induction p using Nat.strong_induction_on with
        | h p ihOrder =>
          intro u hd hn hp hu
          by_cases hC : C ≤ W u
          · have hm : V u ∈ augmentationIdeal G ^ Nat.card G :=
              (Ideal.pow_le_pow_right (I := augmentationIdeal G) hC) (augmentationWord_mem_power gen weight hmem u)
            rw [augmentationIdeal_pow_card_eq_bot hG, Submodule.mem_bot] at hm
            exact hm
          have hHigher (z : List ι) (hz : W u < W z) : V z = 0 :=
            ihWeight (C - W z) (by omega) z.length (inversions z) z rfl rfl rfl (hu.trans hz)
          have hShorter (z : List ι) (hz : W z = W u) (hlz : z.length < u.length) : V z = 0 :=
            ihLength z.length (by omega) (inversions z) z (by rw [hz, hd]) rfl rfl (hz.symm ▸ hu)
          have hSorted (z : List ι) (hz : W z = W u) (hlz : z.length = u.length)
              (hiz : inversions z < inversions u) : V z = 0 :=
            ihOrder (inversions z) (by omega) z (by rw [hz, hd]) (hlz.trans hn) rfl (hz.symm ▸ hu)
          have hbad : ¬ u.Pairwise (· < ·) := fun h => (not_le_of_gt hu) (weight_le_total_of_sorted weight h)
          obtain ⟨pre, a, b, post, rfl, hab⟩ := exists_adjacent_not_lt hbad
          have hrep (x y : List ι) (hx : x ≠ []) (hxy : ∀ i ∈ x, weight a + weight b ≤ weight i) :
              V (pre ++ x ++ y ++ post) = 0 := by
            have hdpos : 0 < weight a + weight b := (hpos a).trans_le (Nat.le_add_right _ _)
            obtain ⟨hxW, hxL⟩ := replacement_weight_and_length weight hdpos hx hxy
            have hle : W (pre ++ a :: b :: post) ≤ W (pre ++ x ++ y ++ post) := by
              simp only [W, augmentationWordWeight_append, augmentationWordWeight_cons]
              omega
            rcases lt_or_eq_of_le hle with hg | he
            · exact hHigher _ hg
            · have hparts : augmentationWordWeight weight x = weight a + weight b ∧
                  augmentationWordWeight weight y = 0 := by
                simp only [W, augmentationWordWeight_append, augmentationWordWeight_cons] at he
                omega
              have hy : y = [] := by
                by_contra h
                exact (Nat.ne_of_gt (augmentationWordWeight_pos hpos h)) hparts.2
              apply hShorter _ he.symm
              have hxlen := hxL hparts.1
              simp only [hy, List.append_nil, List.length_append, List.length_cons, hxlen]
              omega
          rcases lt_or_eq_of_le hab with hlt | rfl
          · have hreorder : V (pre ++ b :: a :: post) = 0 := by
              apply hSorted
              · simp only [W, augmentationWordWeight_append, augmentationWordWeight_cons]
                omega
              · simp only [List.length_append, List.length_cons]
              · have h := inversions_swap pre post hlt
                omega
            obtain ⟨w, hw, hwW⟩ := hcomm a b
            have hba : MonoidAlgebra.of Bit G (gen b) * MonoidAlgebra.of Bit G (gen a) =
                (([b, a] : List ι).sublists'.map V).sum := by
              simpa only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, map_mul] using
                of_word_eq_sum_augmentationWords gen [b, a]
            have hcorr : V pre * augmentationDifference ⁅gen a, gen b⁆ *
                (MonoidAlgebra.of Bit G (gen b) * MonoidAlgebra.of Bit G (gen a)) * V post = 0 := by
              rw [mul_assoc (V pre * augmentationDifference ⁅gen a, gen b⁆), ← hw,
                augmentationDifference_word_eq_sum]
              apply sandwich_sum_eq_zero
              intro x hx
              rw [← mul_assoc, hba]
              apply sandwich_sum_eq_zero
              intro y _
              have hsub := List.mem_sublists'.mp (List.mem_of_mem_tail hx)
              simpa only [V, augmentationWord_append, mul_assoc] using
                hrep x y (ne_nil_of_mem_sublists'_tail hx) (fun i hi => hwW i (hsub.subset hi))
            calc
              _ = V pre * (augmentationDifference (gen a) * augmentationDifference (gen b)) * V post := by
                simp only [V, augmentationWord_append, augmentationWord_cons, mul_assoc]
              _ = V (pre ++ b :: a :: post) +
                  V pre * augmentationDifference ⁅gen a, gen b⁆ *
                    (MonoidAlgebra.of Bit G (gen b) * MonoidAlgebra.of Bit G (gen a)) * V post := by
                rw [augmentationDifference_swap]
                simp only [V, augmentationWord_append, augmentationWord_cons, mul_add, add_mul, mul_assoc]
              _ = 0 := by rw [hreorder, hcorr, add_zero]
          · obtain ⟨w, hw, hwW⟩ := hsq b
            calc
              _ = V pre * (augmentationDifference (gen b) ^ 2) * V post := by
                simp only [V, augmentationWord_append, augmentationWord_cons, pow_two, mul_assoc]
              _ = 0 := by
                rw [augmentationDifference_square, ← hw, augmentationDifference_word_eq_sum]
                apply sandwich_sum_eq_zero
                intro x hx
                have hsub := List.mem_sublists'.mp (List.mem_of_mem_tail hx)
                simpa only [V, List.nil_append, List.append_nil, augmentationWord_append, mul_assoc] using
                  hrep x [] (ne_nil_of_mem_sublists'_tail hx) (fun i hi => by simpa only [two_mul] using hwW i (hsub.subset hi))
  exact hzero (C - W l) l.length (inversions l) l rfl rfl rfl hl

/-- The sum of the generator weights, increased by one, is an
upper bound on the augmentation-ideal nilpotence index. -/
theorem augmentationIdeal_pow_eq_bot_of_weighted_generators (hG : IsPGroup 2 G)
    (gen : ι → G) (weight : ι → ℕ) (hpos : ∀ a, 0 < weight a)
    (hmem : ∀ a, augmentationDifference (gen a) ∈ augmentationIdeal G ^ weight a)
    (hsq : ∀ a, ∃ w : List ι, (w.map gen).prod = (gen a) ^ 2 ∧ ∀ i ∈ w, 2 * weight a ≤ weight i)
    (hcomm : ∀ a b, ∃ w : List ι, (w.map gen).prod = ⁅gen a, gen b⁆ ∧
      ∀ i ∈ w, weight a + weight b ≤ weight i)
    (hgen : ∀ g : G, ∃ w : List ι, (w.map gen).prod = g) :
    augmentationIdeal G ^ ((∑ i, weight i) + 1) = ⊥ := by
  apply le_antisymm _ bot_le
  intro a ha
  have hw := augmentationIdeal_pow_mem_wordSpan gen weight hpos hgen _ ha
  have hspan : augmentationWordSpan gen weight ((∑ i, weight i) + 1) ≤ ⊥ := by
    apply Submodule.span_le.mpr
    rintro _ ⟨w, hw, rfl⟩
    change augmentationWord gen w = 0
    exact augmentationWord_eq_zero_above_total hG gen weight hpos hmem hsq hcomm w hw
  change a = 0
  exact hspan hw

end

end QLDPCEncoding
