import QLDPCEncoding.CongruenceDigitWords
import QLDPCEncoding.CongruencePowerSubgroups
import QLDPCEncoding.WeightedAugmentation
import Mathlib.Algebra.BigOperators.Fin

/-!
# Exact augmentation length for the congruence seed

Weight the basis lifts at level `s` by `2^s`. Square and commutator
words respect those weights. The product of all the lifted differences
is nonzero because its group-word expansion has distinct addresses.
-/

namespace QLDPCEncoding

noncomputable section

private theorem augmentationWord_ne_zero_of_addresses {ι G : Type*} [LinearOrder ι] [Group G]
    (gen : ι → G) (haddr : Function.Injective (fun S : Finset ι => (S.sort.map gen).prod))
    {l : List ι} (hl : l.Pairwise (· < ·)) : augmentationWord gen l ≠ 0 := by
  classical
  let g := (l.map gen).prod
  let coeff : MonoidAlgebra Bit G →ₗ[Bit] Bit :=
    (Finsupp.lapply g).comp (MonoidAlgebra.coeffLinearEquiv Bit).toLinearMap
  have hsort (w : List ι) (hw : w.Pairwise (· < ·)) : w.toFinset.sort = w :=
    (List.toFinset_sort (· ≤ ·) (hw.imp fun h => ne_of_lt h)).mpr (hw.imp fun h => h.le)
  have hinj (u : List ι) (hu : u ∈ l.sublists') (hg : (u.map gen).prod = g) : u = l := by
    have hsu := hsort u (hl.sublist (List.mem_sublists'.mp hu))
    have he : u.toFinset = l.toFinset := haddr (by simpa only [hsu, hsort l hl] using hg)
    rw [← hsu, he, hsort l hl]
  have hnodup := List.nodup_sublists'.mpr (show l.Nodup from hl.imp (fun h => ne_of_lt h))
  let f (u : List ι) := coeff (MonoidAlgebra.of Bit G (u.map gen).prod)
  have hsum : (l.sublists'.map f).sum = ∑ u ∈ l.sublists'.toFinset, f u := by
    change ((↑l.sublists' : Multiset (List ι)).map f).sum =
      (l.sublists'.toFinset.val.map f).sum
    exact congrArg (fun S : Finset (List ι) => (S.val.map f).sum) (List.toFinset_eq hnodup)
  have heval : coeff (augmentationWord gen l) = 1 := by
    rw [augmentationWord_eq_sum_of_words, map_list_sum, List.map_map]
    change (l.sublists'.map f).sum = 1
    rw [hsum, Finset.sum_eq_single l]
    · change Finsupp.single g (1 : Bit) g = 1
      exact Finsupp.single_eq_same
    · intro u hu hne
      have h : (u.map gen).prod ≠ g := fun hg => hne (hinj u (List.mem_toFinset.mp hu) hg)
      change Finsupp.single (u.map gen).prod (1 : Bit) g = 0
      simp [Ne.symm h]
    · intro h
      exact (h (List.mem_toFinset.mpr (List.mem_sublists'.mpr (List.Sublist.refl l)))).elim
  intro hzero
  rw [hzero, map_zero] at heval
  exact zero_ne_one heval

namespace CongruenceSeed

open scoped commutatorElement

variable {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I]

/-- Being in the congruence subgroup at index `s` forces a group
difference into the `2^s)-th augmentation power. -/
theorem augmentationDifference_mem_of_filtration (t s : ℕ) {g : Group I t}
    (hg : g ∈ filtration I t s) :
    augmentationDifference g ∈ augmentationIdeal (Group I t) ^ (2 ^ s) := by
  have hle : generatedPowers (⊤ : Subgroup (Group I t)) (2 ^ s) ≤
      augmentationPowerSubgroup (Group I t) (2 ^ s) := by
    apply (Subgroup.closure_le _).mpr
    rintro _ ⟨a, rfl⟩
    change augmentationDifference (a.1 ^ (2 ^ s)) ∈ augmentationIdeal (Group I t) ^ (2 ^ s)
    rw [augmentationDifference_dyadic]
    exact Ideal.pow_mem_pow (augmentationDifference_mem a.1) _
  exact hle ((generatedPowers_top_dyadic (I := I) t s).symm ▸ hg)

private def digitWeight {t : ℕ} (a : DigitIndex I t) : ℕ := 2 ^ digitLevel I a

private theorem sum_two_pow_fin (t : ℕ) : (∑ i : Fin t, (2 : ℕ) ^ i.val) = 2 ^ t - 1 := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last, ih, pow_succ (2 : ℕ) t]
    have h : 0 < (2 : ℕ) ^ t := by positivity
    omega

private theorem sum_digitWeight (N t : ℕ) :
    (∑ a : DigitIndex (Fin (N + 1)) t, digitWeight a) = ((N + 1) ^ 2 - 1) * (2 ^ t - 1) := by
  let d := Module.finrank (ZMod 2) (TraceZero (Fin (N + 1)))
  change (∑ a : Fin t ×ₗ Fin d, (2 : ℕ) ^ (ofLex a).1.val) = _
  rw [Equiv.sum_comp ofLex (fun a : Fin t × Fin d => (2 : ℕ) ^ a.1.val), Fintype.sum_prod_type]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum,
    sum_two_pow_fin]
  rw [show d = (N + 1) ^ 2 - 1 by simp only [d, finrank_traceZero, Fintype.card_fin]]
  rfl

private theorem digitWeight_sum_le (a b : ℕ) : 2 ^ a + 2 ^ b ≤ (2 : ℕ) ^ (a + b + 1) := by
  calc
    _ ≤ (2 : ℕ) ^ (a + b) + 2 ^ (a + b) := Nat.add_le_add
      (Nat.pow_le_pow_right (by decide) (Nat.le_add_right _ _))
      (Nat.pow_le_pow_right (by decide) (Nat.le_add_left _ _))
    _ = _ := by rw [pow_succ, Nat.mul_two]

/-- The augmentation power at the stated congruence baseline
index is zero. -/
theorem congruence_augmentation_pow_eq_bot (N t : ℕ) :
    augmentationIdeal (Group (Fin (N + 1)) t) ^ (1 + ((N + 1) ^ 2 - 1) * (2 ^ t - 1)) = ⊥ := by
  let J := Fin (N + 1)
  let gen := filtrationBasisGen J (t := t)
  let w : DigitIndex J t → ℕ := digitWeight
  have hpos (a : DigitIndex J t) : 0 < w a := Nat.pow_pos (by decide)
  have hmem (a : DigitIndex J t) : augmentationDifference (gen a) ∈ augmentationIdeal (Group J t) ^ w a :=
    augmentationDifference_mem_of_filtration t _ (filtrationBasisGen_mem J a)
  have hsq (a : DigitIndex J t) :
      ∃ l : List (DigitIndex J t), (l.map gen).prod = (gen a) ^ 2 ∧ ∀ i ∈ l, 2 * w a ≤ w i := by
    obtain ⟨l, _, hlevel, hprod⟩ := exists_filtration_word J t (digitLevel J a + 1) ((gen a) ^ 2)
      (square_mem_filtration _ (filtrationBasisGen_mem J a))
    refine ⟨l, hprod, fun i hi => ?_⟩
    calc
      2 * w a = 2 ^ (digitLevel J a + 1) := by simp only [w, digitWeight, pow_succ, Nat.mul_comm]
      _ ≤ w i := Nat.pow_le_pow_right (by decide) (hlevel i hi)
  have hcomm (a b : DigitIndex J t) :
      ∃ l : List (DigitIndex J t), (l.map gen).prod = ⁅gen a, gen b⁆ ∧ ∀ i ∈ l, w a + w b ≤ w i := by
    obtain ⟨l, _, hlevel, hprod⟩ := exists_filtration_word J t (digitLevel J a + digitLevel J b + 1) ⁅gen a, gen b⁆
      (commutator_mem_filtration _ _ (filtrationBasisGen_mem J a) (filtrationBasisGen_mem J b))
    exact ⟨l, hprod, fun i hi => (digitWeight_sum_le _ _).trans (Nat.pow_le_pow_right (by decide) (hlevel i hi))⟩
  have hgen (g : Group J t) : ∃ l : List (DigitIndex J t), (l.map gen).prod = g := by
    obtain ⟨l, _, _, h⟩ := exists_filtration_word J t 0 g (by simp)
    exact ⟨l, h⟩
  have h := augmentationIdeal_pow_eq_bot_of_weighted_generators (isPGroup_fin_succ N t) gen w hpos
    hmem hsq hcomm hgen
  simpa only [w, J, sum_digitWeight, Nat.add_comm] using h

/-- At the preceding exponent the product of the lifted differences
gives a nonzero element of the augmentation power. -/
theorem congruence_augmentation_pow_ne_bot (N t : ℕ) :
    augmentationIdeal (Group (Fin (N + 1)) t) ^ (((N + 1) ^ 2 - 1) * (2 ^ t - 1)) ≠ ⊥ := by
  let J := Fin (N + 1)
  let gen := filtrationBasisGen J (t := t)
  let l := (Finset.univ : Finset (DigitIndex J t)).sort
  have hsort : l.Pairwise (· < ·) := (Finset.sortedLT_sort _).pairwise
  have hne := augmentationWord_ne_zero_of_addresses gen (filtrationAddress_bijective N t).1 hsort
  have hmem := augmentationWord_mem_power gen digitWeight
    (fun a => augmentationDifference_mem_of_filtration t _ (filtrationBasisGen_mem J a)) l
  have hweight : augmentationWordWeight digitWeight l = ((N + 1) ^ 2 - 1) * (2 ^ t - 1) := by
    rw [augmentationWordWeight_eq_sum_toFinset _ (show l.Nodup from hsort.imp fun h => ne_of_lt h)]
    simp only [l, Finset.sort_toFinset, J, sum_digitWeight]
  intro hz
  rw [hweight, hz, Submodule.mem_bot] at hmem
  exact hne hmem

/-- The binary augmentation ideal of the level-two congruence seed
vanishes exactly at and above the stated nilpotence index. -/
theorem congruence_augmentation_pow_eq_bot_iff (N t ell : ℕ) :
    augmentationIdeal (Group (Fin (N + 1)) t) ^ ell = ⊥ ↔
      1 + ((N + 1) ^ 2 - 1) * (2 ^ t - 1) ≤ ell := by
  constructor
  · intro h
    by_contra! hs
    have hle := Ideal.pow_le_pow_right (I := augmentationIdeal (Group (Fin (N + 1)) t))
      (show ell ≤ ((N + 1) ^ 2 - 1) * (2 ^ t - 1) by omega)
    rw [h] at hle
    exact congruence_augmentation_pow_ne_bot N t (le_antisymm hle bot_le)
  · intro h
    have hle := Ideal.pow_le_pow_right (I := augmentationIdeal (Group (Fin (N + 1)) t)) h
    rw [congruence_augmentation_pow_eq_bot] at hle
    exact le_antisymm hle bot_le

end CongruenceSeed

end

end QLDPCEncoding
