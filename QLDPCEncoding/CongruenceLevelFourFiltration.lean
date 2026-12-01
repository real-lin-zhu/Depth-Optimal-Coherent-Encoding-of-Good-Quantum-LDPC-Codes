import QLDPCEncoding.CongruenceLevelFourMonomials

/-!
# Degree in the level-four group algebras

A commutator of two level-four generators begins at degree at least
four. Swapping neighboring augmentation differences therefore
preserves the product in its lowest possible degree. Each augmentation
power is spanned by the ordered monomials of the corresponding degree
or higher.
-/

namespace QLDPCEncoding.CongruenceSeed

noncomputable section

open scoped commutatorElement

private theorem coordinateWord_pow {A : Type*} [Monoid A] {n : ℕ}
    (f : Fin n → A) (e : Fin n → ℕ) :
    ((List.ofFn fun i => List.replicate (e i) i).flatten.map f).prod =
      (List.ofFn fun i => f i ^ e i).prod := by
  simp only [List.map_flatten, List.prod_flatten, List.map_ofFn, Function.comp_def,
    List.map_replicate, List.prod_replicate]

private def coordinateWord {n : ℕ} (e : Fin n → ℕ) : List (Fin n) :=
  (List.ofFn fun i => List.replicate (e i) i).flatten

private theorem coordinateWord_count {n : ℕ} (e : Fin n → ℕ) (j : Fin n) :
    (coordinateWord e).count j = e j := by
  simp [coordinateWord, List.count_flatten, List.map_ofFn, List.sum_ofFn, Function.comp_def,
    List.count_replicate]

private theorem coordinateWord_length {n : ℕ} (e : Fin n → ℕ) :
    (coordinateWord e).length = ∑ i, e i := by
  simp only [coordinateWord, List.length_flatten, List.map_ofFn, Function.comp_def,
    List.length_replicate, List.sum_ofFn]

private theorem coordinateWord_monomial (N t : ℕ) (e : LevelFourIndex (Fin (N + 1)) → ℕ) :
    augmentationWord (fun i => levelFourGen (Fin (N + 1)) i t) (coordinateWord e) =
      levelFourMonomial (Fin (N + 1)) t e :=
  coordinateWord_pow _ _

private theorem levelFourDifference_mem_layer_power (N t s : ℕ)
    (g : LevelFour (Fin (N + 1)) t)
    (hg : g.1 ∈ filtration (Fin (N + 1)) (t + 1) (s + 1)) :
    augmentationDifference g ∈ augmentationIdeal (LevelFour (Fin (N + 1)) t) ^ (2 ^ s) := by
  let I := Fin (N + 1)
  by_cases h : s ≤ t
  · obtain ⟨e, rfl⟩ := levelFourAddress_surjective I t g
    have hred := (levelFourReduce_eq_one_iff s t h _).mpr hg
    rw [levelFourAddress_reduce] at hred
    let zero : LevelFourExponents I s := fun _ => ⟨0, by positivity⟩
    have hzero : levelFourAddress I s zero = 1 := by
      simp only [levelFourAddress, zero, pow_zero, List.ofFn_const, List.prod_replicate, one_pow]
    have htrunc := (levelFourAddress_bijective N s).injective (hred.trans hzero.symm)
    let S := augmentationPowerSubgroup (LevelFour I t) (2 ^ s)
    change levelFourAddress I t e ∈ S
    apply S.list_prod_mem
    intro a ha
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp ha
    have hmod : (e i).val % 2 ^ s = 0 := congrArg Fin.val (congrFun htrunc i)
    have hex := Nat.mod_add_div (e i).val (2 ^ s)
    rw [hmod, zero_add] at hex
    let u := levelFourGen I i t
    change u ^ (e i).val ∈ S
    rw [← hex, pow_mul u (2 ^ s)]
    apply S.pow_mem
    change augmentationDifference (u ^ (2 ^ s : ℕ)) ∈ augmentationIdeal _ ^ (2 ^ s)
    rw [augmentationDifference_dyadic]
    exact Ideal.pow_mem_pow (augmentationDifference_mem u) _
  · have hl : ¬ s + 1 ≤ t + 1 := by omega
    have hg' : g.1 = 1 := by rwa [filtration, dif_neg hl, Subgroup.mem_bot] at hg
    have he : g = 1 := Subtype.ext hg'
    rw [he, augmentationDifference_one]
    exact Ideal.zero_mem _

private theorem levelFourDifference_swap_mem (N t : ℕ)
    (i j : LevelFourIndex (Fin (N + 1))) :
    let gen := fun k => levelFourGen (Fin (N + 1)) k t
    augmentationDifference (gen i) * augmentationDifference (gen j) -
      augmentationDifference (gen j) * augmentationDifference (gen i) ∈
        augmentationIdeal (LevelFour (Fin (N + 1)) t) ^ 3 := by
  let I := Fin (N + 1)
  let u := levelFourGen I i t
  let v := levelFourGen I j t
  let J := augmentationIdeal (LevelFour I t)
  have hc : (⁅u, v⁆ : LevelFour I t).1 ∈ filtration I (t + 1) (2 + 1) :=
    commutator_mem_filtration 1 1 u.2 v.2
  have hmem : augmentationDifference ⁅u, v⁆ ∈ J ^ 3 :=
    (Ideal.pow_le_pow_right (I := J) (by decide : 3 ≤ (2 : ℕ) ^ 2))
      (levelFourDifference_mem_layer_power N t 2 _ hc)
  change augmentationDifference u * augmentationDifference v -
    augmentationDifference v * augmentationDifference u ∈ J ^ 3
  rw [augmentationDifference_swap v u, add_sub_cancel_left]
  exact (J ^ 3).mul_mem_right _ ((J ^ 3).mul_mem_right _ hmem)

private theorem augmentationWordWeight_one {S : Type*} (l : List S) :
    augmentationWordWeight (fun _ : S => 1) l = l.length := by
  induction l with
  | nil => rfl
  | cons _ l ih =>
    simp only [augmentationWordWeight_cons, ih, List.length_cons, Nat.add_comm]

private theorem augmentationDifference_mem_first_power {H : Type*} [_root_.Group H] (g : H) :
    augmentationDifference g ∈ augmentationIdeal H ^ 1 := by
  simpa only [pow_one] using Ideal.pow_mem_pow (augmentationDifference_mem g) 1

private theorem augmentationWord_mem_length_power {H S : Type*} [_root_.Group H]
    (gen : S → H) (l : List S) :
    augmentationWord gen l ∈ augmentationIdeal H ^ l.length := by
  simpa only [augmentationWordWeight_one] using augmentationWord_mem_power gen (fun _ => 1)
    (fun i => augmentationDifference_mem_first_power (gen i)) l

private theorem augmentationWord_sub_perm_mem {H S : Type*} [_root_.Group H]
    (gen : S → H) (hcomm : ∀ a b, augmentationDifference (gen a) * augmentationDifference (gen b) -
        augmentationDifference (gen b) * augmentationDifference (gen a) ∈ augmentationIdeal H ^ 3)
    {l k : List S} (hp : l.Perm k) :
    augmentationWord gen l - augmentationWord gen k ∈ augmentationIdeal H ^ (l.length + 1) := by
  induction hp with
  | nil => simp
  | @cons a l k _ ih =>
    simp only [augmentationWord_cons, ← mul_sub, List.length_cons]
    have hm := Ideal.mul_mem_mul (augmentationDifference_mem_first_power (gen a)) ih
    rw [← Ideal.IsTwoSided.pow_add, Nat.add_left_comm 1] at hm
    exact hm
  | swap a b l =>
    simp only [augmentationWord_cons, ← mul_assoc, ← sub_mul, List.length_cons]
    have hm := Ideal.mul_mem_mul (hcomm b a) (augmentationWord_mem_length_power gen l)
    rw [← Ideal.IsTwoSided.pow_add, Nat.add_comm 3] at hm
    exact hm
  | @trans l m k h₁ _ ih₁ ih₂ =>
    have he := h₁.length_eq
    rw [← he] at ih₂
    have hm := (augmentationIdeal H ^ (l.length + 1)).add_mem ih₁ ih₂
    rwa [sub_add_sub_cancel] at hm

/-- In the associated degree, ordered monomials multiply by adding
their exponent vectors. The difference has one higher augmentation
degree, including when the summed monomial vanishes at a truncation. -/
theorem levelFourMonomial_mul_sub_mem (N t : ℕ)
    (e f : LevelFourIndex (Fin (N + 1)) → ℕ) :
    levelFourMonomial (Fin (N + 1)) t e * levelFourMonomial (Fin (N + 1)) t f -
      levelFourMonomial (Fin (N + 1)) t (fun i => e i + f i) ∈
        augmentationIdeal (LevelFour (Fin (N + 1)) t) ^ ((∑ i, e i) + (∑ i, f i) + 1) := by
  have hp : (coordinateWord e ++ coordinateWord f).Perm (coordinateWord (fun i => e i + f i)) :=
    List.perm_iff_count.mpr fun i => by rw [List.count_append, coordinateWord_count,
      coordinateWord_count, coordinateWord_count]
  simpa only [augmentationWord_append, coordinateWord_monomial, List.length_append,
    coordinateWord_length] using augmentationWord_sub_perm_mem (fun i => levelFourGen (Fin (N + 1)) i t)
      (levelFourDifference_swap_mem N t) hp

/-- The binary span of bounded ordered monomials of degree at least
`d` in the finite algebra. -/
def levelFourDegreeSpan (N t d : ℕ) :
    Submodule Bit (MonoidAlgebra Bit (LevelFour (Fin (N + 1)) t)) :=
  Submodule.span Bit {x | ∃ e : LevelFourExponents (Fin (N + 1)) t,
    d ≤ ∑ i, (e i).val ∧ levelFourMonomialBasis N t e = x}

private theorem levelFourDegreeSpan_antitone (N t : ℕ) : Antitone (levelFourDegreeSpan N t) :=
  fun _ _ h => Submodule.span_mono fun _ ⟨e, he, hx⟩ => ⟨e, h.trans he, hx⟩

private theorem levelFourGen_words (N t : ℕ) (g : LevelFour (Fin (N + 1)) t) :
    ∃ l : List (LevelFourIndex (Fin (N + 1))), (l.map (fun i => levelFourGen (Fin (N + 1)) i t)).prod = g := by
  obtain ⟨e, he⟩ := levelFourAddress_surjective (Fin (N + 1)) t g
  exact ⟨coordinateWord (fun i => (e i).val), (coordinateWord_pow _ _).trans he⟩

private theorem levelFourWord_mem_degreeSpan (N t : ℕ)
    (l : List (LevelFourIndex (Fin (N + 1)))) :
    augmentationWord (fun i => levelFourGen (Fin (N + 1)) i t) l ∈ levelFourDegreeSpan N t l.length := by
  let I := Fin (N + 1)
  let G := LevelFour I t
  let gen := fun i => levelFourGen I i t
  let J := augmentationIdeal G
  let cap := Nat.card G
  have hnil : J ^ cap = ⊥ :=
    augmentationIdeal_pow_card_eq_bot ((isPGroup_fin_succ N (t + 1)).to_subgroup _)
  have hstep (r : ℕ) : ∀ w : List (LevelFourIndex I), cap - w.length = r →
      augmentationWord gen w ∈ levelFourDegreeSpan N t w.length := by
    induction r using Nat.strong_induction_on with
    | h r ih =>
      intro w hr
      by_cases hcap : cap ≤ w.length
      · have hz := (Ideal.pow_le_pow_right (I := J) hcap) (augmentationWord_mem_length_power gen w)
        rw [hnil, Submodule.mem_bot] at hz
        rw [hz]
        exact Submodule.zero_mem _
      let e := fun i => w.count i
      have hp : w.Perm (coordinateWord e) :=
        List.perm_iff_count.mpr fun i => (coordinateWord_count e i).symm
      have hm : augmentationWord gen w - levelFourMonomial I t e ∈ J ^ (w.length + 1) := by
        simpa only [gen, I, coordinateWord_monomial] using
          augmentationWord_sub_perm_mem gen (levelFourDifference_swap_mem N t) hp
      have hs := augmentationIdeal_pow_mem_wordSpan gen (fun _ => 1) (fun _ => Nat.one_pos)
        (levelFourGen_words N t) _ hm
      have hspan : augmentationWordSpan gen (fun _ => 1) (w.length + 1) ≤
          levelFourDegreeSpan N t w.length := by
        apply Submodule.span_le.mpr
        rintro _ ⟨u, hu, rfl⟩
        rw [augmentationWordWeight_one] at hu
        exact levelFourDegreeSpan_antitone N t (by omega : w.length ≤ u.length)
          (ih (cap - u.length) (by omega) u rfl)
      have he : levelFourMonomial I t e ∈ levelFourDegreeSpan N t w.length := by
        by_cases hfit : ∀ i, e i < 2 ^ t
        · apply Submodule.subset_span
          refine ⟨fun i => ⟨e i, hfit i⟩, ?_, levelFourMonomialBasis_apply N t _⟩
          exact (hp.length_eq.trans (coordinateWord_length e)).le
        · push Not at hfit
          obtain ⟨i, hi⟩ := hfit
          rw [levelFourMonomial_eq_zero_of_exponent_ge I e i hi]
          exact Submodule.zero_mem _
      have hadd := (levelFourDegreeSpan N t w.length).add_mem (hspan hs) he
      rwa [sub_add_cancel] at hadd
  exact hstep (cap - l.length) l rfl

/-- The degree filtration of the ordered monomial basis equals the
augmentation-ideal power filtration at every finite level. -/
theorem levelFourDegreeSpan_eq_augmentation_pow (N t d : ℕ) :
    levelFourDegreeSpan N t d =
      (augmentationIdeal (LevelFour (Fin (N + 1)) t) ^ d).restrictScalars Bit := by
  let I := Fin (N + 1)
  let G := LevelFour I t
  let gen := fun i => levelFourGen I i t
  let J := augmentationIdeal G
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨e, hd, rfl⟩
    let w := coordinateWord (fun i => (e i).val)
    have hw := augmentationWord_mem_length_power gen w
    rw [coordinateWord_length] at hw
    change levelFourMonomialBasis N t e ∈ J ^ d
    rw [levelFourMonomialBasis_apply, ← coordinateWord_monomial]
    exact (Ideal.pow_le_pow_right (I := J) hd) hw
  · intro x hx
    have hm : x ∈ J ^ d := hx
    have hs := augmentationIdeal_pow_mem_wordSpan gen (fun _ => 1) (fun _ => Nat.one_pos)
      (levelFourGen_words N t) d hm
    have hspan : augmentationWordSpan gen (fun _ => 1) d ≤ levelFourDegreeSpan N t d := by
      apply Submodule.span_le.mpr
      rintro _ ⟨l, hl, rfl⟩
      rw [augmentationWordWeight_one] at hl
      exact levelFourDegreeSpan_antitone N t hl (levelFourWord_mem_degreeSpan N t l)
    exact hspan hs

/-- An element belongs to an augmentation power exactly when all
monomial coefficients in lower degrees vanish. -/
theorem levelFour_mem_augmentation_pow_iff (N t d : ℕ)
    (x : MonoidAlgebra Bit (LevelFour (Fin (N + 1)) t)) :
    x ∈ augmentationIdeal (LevelFour (Fin (N + 1)) t) ^ d ↔
      ∀ e : LevelFourExponents (Fin (N + 1)) t, (∑ i, (e i).val) < d →
        (levelFourMonomialBasis N t).repr x e = 0 := by
  classical
  change x ∈ (augmentationIdeal (LevelFour (Fin (N + 1)) t) ^ d).restrictScalars Bit ↔ _
  rw [← levelFourDegreeSpan_eq_augmentation_pow]
  let b := levelFourMonomialBasis N t
  constructor
  · intro hx
    change x ∈ Submodule.span Bit _ at hx
    refine Submodule.span_induction (p := fun a _ => ∀ e : LevelFourExponents (Fin (N + 1)) t,
      (∑ i, (e i).val) < d → b.repr a e = 0) ?_ ?_ ?_ ?_ hx
    · rintro _ ⟨a, ha, rfl⟩ e he
      have hne : a ≠ e := by
        intro h
        subst a
        exact (not_lt_of_ge ha) he
      change b.repr (b a) e = 0
      simp only [Module.Basis.repr_self, Finsupp.single_apply, if_neg hne]
    · intro e he
      simp
    · intro a c _ _ ha hc e he
      simp [ha e he, hc e he]
    · intro r a _ ha e he
      simp [ha e he]
  · intro h
    rw [← b.sum_repr x]
    apply Submodule.sum_mem
    intro e _
    by_cases he : d ≤ ∑ i, (e i).val
    · exact (levelFourDegreeSpan N t d).smul_mem _
        (Submodule.subset_span ⟨e, he, rfl⟩)
    · rw [h e (Nat.lt_of_not_ge he), zero_smul]
      exact Submodule.zero_mem _

end

end QLDPCEncoding.CongruenceSeed
