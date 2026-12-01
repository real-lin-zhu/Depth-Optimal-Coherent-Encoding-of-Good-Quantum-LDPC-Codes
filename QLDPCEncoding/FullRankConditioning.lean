import QLDPCEncoding.FullRankLocalDistribution

/-!
# Conditioning independent checks on full row rank

The exact finite counting identity for a conditional sample changes a
failure bound by the reciprocal of the conditioning event's mass.
-/

namespace QLDPCEncoding

noncomputable section

theorem finiteUniformMass_nonneg (Ω : Type*) (p : Ω → Prop) : 0 ≤ finiteUniformMass Ω p := by
  unfold finiteUniformMass
  positivity

theorem finiteUniformMass_le_one {Ω : Type*} [Finite Ω] [Nonempty Ω] (p : Ω → Prop) :
    finiteUniformMass Ω p ≤ 1 := by
  unfold finiteUniformMass
  have hpos : 0 < (Nat.card Ω : ℝ) := by exact_mod_cast Nat.card_pos
  apply (div_le_one hpos).mpr
  exact_mod_cast Nat.card_le_card_of_injective (Subtype.val : {x : Ω // p x} → Ω) Subtype.val_injective

theorem finiteUniformMass_add_compl {Ω : Type*} [Finite Ω] [Nonempty Ω] (p : Ω → Prop) :
    finiteUniformMass Ω p + finiteUniformMass Ω (fun x => ¬ p x) = 1 := by
  classical
  have hcard := Nat.card_congr (Equiv.sumCompl p)
  rw [Nat.card_sum] at hcard
  have hpos : (Nat.card Ω : ℝ) ≠ 0 := by exact_mod_cast Nat.card_pos.ne'
  unfold finiteUniformMass
  rw [← add_div, ← Nat.cast_add, hcard, div_self hpos]

/-- The mass of a test within a condition is the condition's mass
times the fraction of its samples satisfying the test. -/
theorem finiteUniformMass_condition {Ω : Type*} [Finite Ω] [Nonempty Ω] (p q : Ω → Prop) :
    finiteUniformMass Ω (fun x => p x ∧ q x) =
      finiteUniformMass Ω p * finiteUniformMass {x : Ω // p x} (fun x => q x.1) := by
  have hpos : (Nat.card Ω : ℝ) ≠ 0 := by exact_mod_cast Nat.card_pos.ne'
  let s := {x : Ω // p x}
  let t := {x : Ω // p x ∧ q x}
  let e := Equiv.subtypeSubtypeEquivSubtypeInter p q
  by_cases hz : Nat.card s = 0
  · have hle := Nat.card_le_card_of_injective (fun x : t => (⟨x.1, x.2.1⟩ : s))
      (fun _ _ h => Subtype.ext (congrArg (fun y : s => y.1) h))
    have hzt : Nat.card t = 0 := Nat.eq_zero_of_le_zero (hle.trans_eq hz)
    change (Nat.card t : ℝ) / Nat.card Ω = (Nat.card s : ℝ) / Nat.card Ω * _
    simp only [hz, hzt, Nat.cast_zero, zero_div, zero_mul]
  · have hs : (Nat.card s : ℝ) ≠ 0 := by exact_mod_cast hz
    unfold finiteUniformMass
    rw [Nat.card_congr e]
    change (Nat.card t : ℝ) / Nat.card Ω = (Nat.card s : ℝ) / Nat.card Ω * ((Nat.card t : ℝ) / Nat.card s)
    field_simp [hpos, hs]

variable {A C D : Type} [Fintype A] [Fintype C] [Fintype D]

/-- The ordinary rank test has an exponentially small failure mass
when the column count exceeds the row count. -/
theorem finiteUniformMass_not_fullRowRank_le_of_gap (gap : ℕ) (hgap : Fintype.card C + gap ≤ Fintype.card A) :
    finiteUniformMass (Matrix C A Bit) (fun M => ¬ Function.Surjective M.mulVec) ≤ 1 / 2 ^ gap := by
  have h := finiteUniformMass_le_div_of_card_mul_le (p := fun M : Matrix C A Bit => ¬ Function.Surjective M.mulVec)
    (by positivity) (card_rank_deficient_mul_two_pow (C := C) (B := A))
  have h' : finiteUniformMass (Matrix C A Bit) (fun M => ¬ Function.Surjective M.mulVec) ≤
      ((2 ^ Fintype.card C - 1 : ℕ) : ℝ) / (2 : ℝ) ^ Fintype.card A := by
    simpa only [Nat.cast_pow, Nat.cast_ofNat] using h
  exact h'.trans (paired_rank_fraction_le_of_gap (C := C) (B := A) gap hgap)

/-- Both matrices satisfy the ordinary full-row-rank test. -/
def BothFullRowRank (p : Matrix C A Bit × Matrix D A Bit) : Prop :=
  Function.Surjective p.1.mulVec ∧ Function.Surjective p.2.mulVec

private theorem finiteUniformMass_not_product_condition_le {U V : Type*}
    [Finite U] [Nonempty U] [Finite V] [Nonempty V] (p : U → Prop) (q : V → Prop) :
    finiteUniformMass (U × V) (fun x => ¬ (p x.1 ∧ q x.2)) ≤
      finiteUniformMass U (fun x => ¬ p x) + finiteUniformMass V (fun y => ¬ q y) := by
  let f (x : U × V) := ¬ p x.1
  let g (x : U × V) := ¬ q x.2
  have hcover (x : U × V) (h : ¬ (p x.1 ∧ q x.2)) : f x ∨ g x := by
    by_cases hp : p x.1
    · exact Or.inr fun hq => h ⟨hp, hq⟩
    · exact Or.inl hp
  exact (finiteUniformMass_mono hcover).trans <|
    (finiteUniformMass_or_le f g).trans_eq <|
      congrArg₂ (· + ·) (finiteUniformMass_fst (fun x => ¬ p x)) (finiteUniformMass_snd (fun y => ¬ q y))

theorem finiteUniformMass_not_bothFullRowRank_le :
    finiteUniformMass (Matrix C A Bit × Matrix D A Bit) (fun p => ¬ BothFullRowRank p) ≤
      finiteUniformMass (Matrix C A Bit) (fun M => ¬ Function.Surjective M.mulVec) +
        finiteUniformMass (Matrix D A Bit) (fun M => ¬ Function.Surjective M.mulVec) :=
  finiteUniformMass_not_product_condition_le (fun M : Matrix C A Bit => Function.Surjective M.mulVec)
    (fun M : Matrix D A Bit => Function.Surjective M.mulVec)

/-- The sample space after conditioning on both ranks is precisely the
product of the two full-rank sample spaces. -/
theorem finiteUniformMass_fullRank_pair_condition (event : Matrix C A Bit × Matrix D A Bit → Prop) :
    finiteUniformMass (Matrix C A Bit × Matrix D A Bit) (fun p => BothFullRowRank p ∧ event p) =
      finiteUniformMass (Matrix C A Bit × Matrix D A Bit) BothFullRowRank *
        finiteUniformMass (FullRowRankMatrix C A × FullRowRankMatrix D A) (fun p => event (p.1.1, p.2.1)) := by
  let e : {p : Matrix C A Bit × Matrix D A Bit // BothFullRowRank p} ≃
      FullRowRankMatrix C A × FullRowRankMatrix D A :=
    Equiv.subtypeProdEquivProd (p := fun M : Matrix C A Bit => Function.Surjective M.mulVec)
      (q := fun M : Matrix D A Bit => Function.Surjective M.mulVec)
  rw [finiteUniformMass_condition]
  exact congrArg (finiteUniformMass (Matrix C A Bit × Matrix D A Bit) BothFullRowRank * ·)
    (finiteUniformMass_equiv e (fun p => event (p.1.1, p.2.1)))

theorem finiteUniformMass_fullRank_pair_le_of_bounds (event : Matrix C A Bit × Matrix D A Bit → Prop)
    (delta : ℝ) (hdelta : delta ≤ 1 / 4)
    (hC : finiteUniformMass (Matrix C A Bit) (fun M => ¬ Function.Surjective M.mulVec) ≤ delta)
    (hD : finiteUniformMass (Matrix D A Bit) (fun M => ¬ Function.Surjective M.mulVec) ≤ delta)
    (hevent : finiteUniformMass (Matrix C A Bit × Matrix D A Bit) event ≤ delta) :
    finiteUniformMass (FullRowRankMatrix C A × FullRowRankMatrix D A) (fun p => event (p.1.1, p.2.1)) ≤ 2 * delta := by
  let Ω := Matrix C A Bit × Matrix D A Bit
  let a := finiteUniformMass Ω BothFullRowRank
  let b := finiteUniformMass (FullRowRankMatrix C A × FullRowRankMatrix D A) (fun p => event (p.1.1, p.2.1))
  have hbad := finiteUniformMass_not_bothFullRowRank_le (A := A) (C := C) (D := D)
  have ht := finiteUniformMass_add_compl (Ω := Ω) BothFullRowRank
  have ha : 1 / 2 ≤ a := by
    change a + _ = 1 at ht
    linarith only [ht, hbad, hC, hD, hdelta]
  have hab : a * b ≤ delta := by
    have h := finiteUniformMass_mono (fun (p : Ω) (hp : BothFullRowRank p ∧ event p) => hp.2)
    rw [finiteUniformMass_fullRank_pair_condition event] at h
    exact h.trans hevent
  have hb : (1 / 2) * b ≤ a * b := mul_le_mul_of_nonneg_right ha (finiteUniformMass_nonneg _ _)
  change b ≤ 2 * delta
  linarith only [hb, hab]

end

end QLDPCEncoding
