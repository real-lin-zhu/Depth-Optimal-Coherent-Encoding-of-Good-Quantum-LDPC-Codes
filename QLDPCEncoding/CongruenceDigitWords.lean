import QLDPCEncoding.CongruenceSquares
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Prod.Lex

/-!
# Ordered words from the binary congruence digits

Choose one lift for each basis matrix in each quotient. Clearing the
first digit and continuing in the next subgroup expresses every element
as an ordered product in which each lift is used at most once.
-/

namespace QLDPCEncoding.CongruenceSeed

variable (I : Type*) [Fintype I] [DecidableEq I] [Nonempty I]

/-- A basis position in one of the successive binary digits. -/
abbrev DigitIndex (t : ℕ) :=
  Fin t ×ₗ Fin (Module.finrank (ZMod 2) (TraceZero I))

def digitLevel {t : ℕ} (a : DigitIndex I t) : ℕ := (ofLex a).1.val

private noncomputable def levelLift (t s : ℕ) (h : s < t)
    (a : Fin (Module.finrank (ZMod 2) (TraceZero I))) : filtration I t s :=
  Classical.choose (filtrationDigit_surjective (I := I) t s h (Module.finBasis (ZMod 2) (TraceZero I) a))

private theorem filtrationDigit_levelLift (t s : ℕ) (h : s < t)
    (a : Fin (Module.finrank (ZMod 2) (TraceZero I))) :
    filtrationDigit t s h (levelLift I t s h a) = Module.finBasis (ZMod 2) (TraceZero I) a :=
  Classical.choose_spec (filtrationDigit_surjective (I := I) t s h _)

/-- A lift of the specified digit basis vector into the congruence seed. -/
noncomputable def filtrationBasisGen {t : ℕ} (a : DigitIndex I t) : Group I t :=
  (levelLift I t (digitLevel I a) (ofLex a).1.isLt (ofLex a).2).1

theorem filtrationBasisGen_mem {t : ℕ} (a : DigitIndex I t) :
    filtrationBasisGen I a ∈ filtration I t (digitLevel I a) :=
  (levelLift I t (digitLevel I a) (ofLex a).1.isLt (ofLex a).2).2

private theorem exists_word_at_level (t s : ℕ) (h : s < t) (X : TraceZero I) :
    ∃ l : List (DigitIndex I t), l.Pairwise (· < ·) ∧ (∀ a ∈ l, digitLevel I a = s) ∧
      ∃ g : filtration I t s, g.1 = (l.map (filtrationBasisGen I)).prod ∧ filtrationDigit t s h g = X := by
  classical
  let b := Module.finBasis (ZMod 2) (TraceZero I)
  let S := Finset.univ.filter fun a => b.repr X a ≠ 0
  let w := S.sort
  let liftIndex : Fin (Module.finrank (ZMod 2) (TraceZero I)) → DigitIndex I t := fun a =>
    toLex (⟨s, h⟩, a)
  let g : filtration I t s := (w.map (levelLift I t s h)).prod
  refine ⟨w.map liftIndex, ?_, ?_, g, ?_, ?_⟩
  · rw [List.pairwise_map]
    refine (Finset.sortedLT_sort S).pairwise.imp ?_
    intro a d hlt
    change toLex ((⟨s, h⟩ : Fin t), a) < toLex ((⟨s, h⟩ : Fin t), d)
    exact Prod.Lex.toLex_lt_toLex.mpr (Or.inr ⟨rfl, hlt⟩)
  · intro a ha
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp ha
    rfl
  · change (filtration I t s).subtype (w.map (levelLift I t s h)).prod =
      ((w.map liftIndex).map (filtrationBasisGen I)).prod
    simp only [map_list_prod, List.map_map]
    rfl
  · let f := filtrationDigitHom (I := I) t s h
    have hd (u : List (Fin (Module.finrank (ZMod 2) (TraceZero I)))) :
        (f (u.map (levelLift I t s h)).prod).toAdd = (u.map b).sum := by
      induction u with
      | nil =>
        change (f 1).toAdd = 0
        exact map_one f
      | cons a u ih =>
        change (f (levelLift I t s h a * (u.map (levelLift I t s h)).prod)).toAdd =
          b a + (u.map b).sum
        rw [map_mul]
        change filtrationDigit t s h (levelLift I t s h a) + (f (u.map (levelLift I t s h)).prod).toAdd = _
        rw [filtrationDigit_levelLift, ih]
    change (f (w.map (levelLift I t s h)).prod).toAdd = X
    rw [hd]
    have hsum : (w.map b).sum = ∑ a ∈ S, b a := by
      change ((↑w : Multiset _).map b).sum = (S.val.map b).sum
      rw [show (↑w : Multiset _) = S.val from S.sort_eq (· ≤ ·)]
    rw [hsum]
    have hone : ∀ x : ZMod 2, x ≠ 0 → x = 1 := by decide
    calc
      _ = ∑ a ∈ S, b.repr X a • b a := by
        apply Finset.sum_congr rfl
        intro a ha
        have hc := hone _ (Finset.mem_filter.mp ha).2
        rw [hc, one_smul]
      _ = ∑ a, b.repr X a • b a := by
        change (∑ a ∈ Finset.univ.filter (fun a => b.repr X a ≠ 0), b.repr X a • b a) = _
        rw [Finset.sum_filter]
        apply Finset.sum_congr rfl
        intro a _
        by_cases ha : b.repr X a = 0 <;> simp [ha]
      _ = X := b.sum_repr X

/-- Every element in a filtration subgroup has a strictly increasing
word of basis lifts at that level and higher. -/
theorem exists_filtration_word (t s : ℕ) (g : Group I t) (hg : g ∈ filtration I t s) :
    ∃ l : List (DigitIndex I t), l.Pairwise (· < ·) ∧
      (∀ a ∈ l, s ≤ digitLevel I a) ∧ (l.map (filtrationBasisGen I)).prod = g := by
  have hdown (n : ℕ) : ∀ s : ℕ, s ≤ t → t - s = n → ∀ g : Group I t, g ∈ filtration I t s →
      ∃ l : List (DigitIndex I t), l.Pairwise (· < ·) ∧
        (∀ a ∈ l, s ≤ digitLevel I a) ∧ (l.map (filtrationBasisGen I)).prod = g := by
    induction n with
    | zero =>
      intro u hu htu k hk
      have heu : u = t := by omega
      rw [heu, filtration_last, Subgroup.mem_bot] at hk
      exact ⟨[], .nil, by simp, hk.symm⟩
    | succ n ih =>
      intro u hu htu k hk
      have hut : u < t := by omega
      let x : filtration I t u := ⟨k, hk⟩
      obtain ⟨l, hsort, hlevel, p, hp, hpx⟩ := exists_word_at_level I t u hut (filtrationDigit t u hut x)
      have hclear : filtrationDigit t u hut (p⁻¹ * x) = 0 := by
        let f := filtrationDigitHom (I := I) t u hut
        have he : f p = f x := hpx
        change f (p⁻¹ * x) = 1
        rw [map_mul, map_inv, he, inv_mul_cancel]
      have hnext := (filtrationDigit_eq_zero_iff t u hut (p⁻¹ * x)).mp hclear
      obtain ⟨r, hrsort, hrlevel, hr⟩ := ih (u + 1) (by omega) (by omega) (p⁻¹ * x).1 hnext
      refine ⟨l ++ r, List.pairwise_append.mpr ⟨hsort, hrsort, ?_⟩, ?_, ?_⟩
      · intro a ha d hd
        apply Prod.Lex.lt_iff.mpr
        left
        change digitLevel I a < digitLevel I d
        have h₁ := hlevel a ha
        have h₂ := hrlevel d hd
        omega
      · intro a ha
        rcases List.mem_append.mp ha with h | h
        · exact (hlevel a h).ge
        · exact (Nat.le_succ u).trans (hrlevel a h)
      · simp only [List.map_append, List.prod_append, ← hp, hr]
        change p.1 * (p.1⁻¹ * k) = k
        rw [← mul_assoc, mul_inv_cancel, one_mul]
  by_cases hs : s ≤ t
  · exact hdown (t - s) s hs rfl g hg
  · have hzero : g = 1 := by
      rwa [filtration, dif_neg hs, Subgroup.mem_bot] at hg
    exact ⟨[], .nil, by simp, hzero.symm⟩

/-- Read the group element described by a subset of the digit basis. -/
noncomputable def filtrationAddress (t : ℕ) (S : Finset (DigitIndex I t)) : Group I t :=
  (S.sort.map (filtrationBasisGen I)).prod

theorem filtrationAddress_surjective (t : ℕ) : Function.Surjective (filtrationAddress I t) := by
  intro g
  obtain ⟨l, hsort, _, hprod⟩ := exists_filtration_word I t 0 g (by simp)
  have hn : l.Nodup := hsort.imp fun h => ne_of_lt h
  have horder := (List.toFinset_sort (· ≤ ·) hn).mpr (hsort.imp fun h => h.le)
  refine ⟨l.toFinset, ?_⟩
  rw [filtrationAddress, horder, hprod]

/-- Binary selection of the ordered lifts gives unique addresses
for all elements of the congruence seed. -/
theorem filtrationAddress_bijective (N t : ℕ) :
    Function.Bijective (filtrationAddress (Fin (N + 1)) t) := by
  classical
  let _ : Fintype (Group (Fin (N + 1)) t) := Fintype.ofFinite _
  refine (Fintype.bijective_iff_surjective_and_card _).mpr ⟨filtrationAddress_surjective _ _, ?_⟩
  rw [← Nat.card_eq_fintype_card (α := Group (Fin (N + 1)) t), card_group_fin_succ]
  simp only [Fintype.card_finset, Fintype.card_lex, Fintype.card_prod, Fintype.card_fin,
    finrank_traceZero, Nat.mul_comm]

end QLDPCEncoding.CongruenceSeed
