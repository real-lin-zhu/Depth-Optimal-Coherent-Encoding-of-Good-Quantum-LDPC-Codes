import QLDPCEncoding.CayleyCosetRounding
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Algebra.Order.Archimedean.Real.Basic

/-!
# Ordinary Cayley expansion from small-set expansion

The argument uses translations of a hypothetical large sparse cut.
Rounding gives a union of cosets that each generator must preserve.
-/

namespace QLDPCEncoding

open scoped symmDiff

noncomputable section

section FiniteGroup

variable {G : Type} [Group G] [Fintype G] [DecidableEq G]

def HasCayleyExpansion (S : Finset G) (ε : ℝ) : Prop :=
  ∀ B : Finset G, 2 * B.card ≤ Fintype.card G → ε * B.card ≤ (cayleyCrossings S B).card

private theorem eq_univ_of_leftTranslate_fixed (S B : Finset G)
    (hGen : Subgroup.closure (S : Set G) = ⊤) (hB : B.Nonempty)
    (hFixed : ∀ s ∈ S, leftTranslate B s = B) : B = Finset.univ := by
  let C : Subgroup G :=
    { carrier := {s | leftTranslate B s = B}
      one_mem' := leftTranslate_one B
      mul_mem' := by
        intro s t hs ht
        change leftTranslate B (s * t) = B
        rw [← leftTranslate_leftTranslate, show leftTranslate B t = B from ht]
        exact hs
      inv_mem' := by
        intro s hs
        change leftTranslate B s⁻¹ = B
        calc
          _ = leftTranslate (leftTranslate B s) s⁻¹ := congrArg (fun X => leftTranslate X s⁻¹) hs.symm
          _ = _ := by rw [leftTranslate_leftTranslate, inv_mul_cancel, leftTranslate_one] }
  have hAll : (⊤ : Subgroup G) ≤ C := by
    rw [← hGen]
    exact (Subgroup.closure_le _).mpr hFixed
  obtain ⟨x, hx⟩ := hB
  apply Finset.eq_univ_of_forall
  intro y
  let s := y * x⁻¹
  have hs : leftTranslate B s = B := hAll (Subgroup.mem_top s)
  have hy : y ∈ leftTranslate B s := mem_leftTranslate.mpr (by simpa [s, mul_inv_rev, mul_assoc] using hx)
  exact hs ▸ hy

set_option maxHeartbeats 1300000 in
private theorem large_Cayley_cut_of_smallSets (S B : Finset G) {θ η ε : ℝ}
    (hGen : Subgroup.closure (S : Set G) = ⊤) (hθ : 0 < θ) (hθ' : θ ≤ 1 / 2) (hη : 0 < η)
    (hSmall : HasSmallCayleyExpansion S θ η) (ell : ℕ) (hEll : 1 ≤ θ * (ell : ℝ))
    (hPeriod : 4 * ε / η ≤ θ / 2) (hSig : 2 * (ell : ℝ) ^ 2 * ε / η ≤ θ)
    (hRound : (8 * ε / η + ε) * (2 : ℝ) ^ ell < 1)
    (hB : θ * Fintype.card G < (B.card : ℝ)) (hB' : 2 * B.card ≤ Fintype.card G) :
    ε * Fintype.card G < ((cayleyCrossings S B).card : ℝ) := by
  let n := Fintype.card G
  let b := (cayleyCrossings S B).card
  let M := (2 : ℝ) ^ ell
  have hn : (0 : ℝ) < n := by exact_mod_cast Fintype.card_pos
  by_contra! hSparse
  have hMass : (4 * (b : ℝ) / η) ≤ θ * n / 2 := calc
    _ ≤ 4 * (ε * n) / η := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hSparse (by norm_num)) hη.le
    _ = (4 * ε / η) * n := by ring
    _ ≤ (θ / 2) * n := mul_le_mul_of_nonneg_right hPeriod hn.le
    _ = _ := by ring
  have hCode : 2 * ((ell : ℝ) ^ 2 * b / η) ≤ θ * n := calc
    _ = 2 * (ell : ℝ) ^ 2 * b / η := by ring
    _ ≤ 2 * (ell : ℝ) ^ 2 * (ε * n) / η :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hSparse (by positivity)) hη.le
    _ = (2 * (ell : ℝ) ^ 2 * ε / η) * n := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hSig hn.le
  have hClose : 2 * (2 * (b : ℝ) / η) ≤ θ * n := calc
    _ = 4 * (b : ℝ) / η := by ring
    _ ≤ θ * n / 2 := hMass
    _ ≤ _ := by linarith only [mul_nonneg hθ.le hn.le]
  obtain ⟨K, hNear, hIndex⟩ := exists_closeTranslateSubgroup S B hθ (hθ'.trans_lt (by norm_num)) hη hSmall ell hEll
    hClose hCode
  let : Fintype K := Fintype.ofFinite _
  let C := cosetMajority K B
  have hError : ((B ∆ C).card : ℝ) ≤ 4 * b / η :=
    (card_symmDiff_cosetMajority_le K B (2 * b / η) hNear).trans_eq (by ring)
  have heSmall : ((B ∆ C).card : ℝ) < θ * n := (hError.trans hMass).trans_lt (half_lt_self (mul_pos hθ hn))
  have hC : C.Nonempty := by
    by_contra h
    have he : C = ∅ := Finset.not_nonempty_iff_eq_empty.mp h
    have hEmpty : B ∆ (∅ : Finset G) = B := by ext x; simp [Finset.mem_symmDiff]
    rw [he, hEmpty] at heSmall
    exact heSmall.not_ge hB.le
  have hProper : C ≠ Finset.univ := by
    intro he
    have hComp : B ∆ (Finset.univ : Finset G) = Finset.univ \ B := by ext x; simp [Finset.mem_symmDiff]
    rw [he, hComp, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
      Nat.cast_sub (Finset.card_le_univ _)] at heSmall
    have hHalf : 2 * (B.card : ℝ) ≤ n := by exact_mod_cast hB'
    have hθn := mul_le_mul_of_nonneg_right hθ' hn.le
    linarith only [heSmall, hHalf, hθn]
  have hIndex' : (n : ℝ) ≤ M * Fintype.card K := by
    rw [Nat.card_eq_fintype_card] at hIndex
    dsimp only [n, M]
    exact_mod_cast hIndex
  have hFixed (s : G) (hs : s ∈ S) : leftTranslate C s = C := by
    have hD₀ : ((B ∆ leftTranslate B s).card : ℝ) ≤ b := by exact_mod_cast card_symmDiff_leftMove_le S B hs
    have hD₁ : ((leftTranslate B s ∆ leftTranslate C s).card : ℝ) ≤ 4 * b / η := by
      rw [card_symmDiff_leftTranslate]
      exact hError
    have hD₂ : ((C ∆ B).card : ℝ) ≤ 4 * b / η := by rw [symmDiff_comm C]; exact hError
    have hT₁ : ((C ∆ leftTranslate C s).card : ℝ) ≤ ((C ∆ B).card : ℝ) +
        ((B ∆ leftTranslate C s).card : ℝ) := by exact_mod_cast card_symmDiff_triangle C B (leftTranslate C s)
    have hT₂ : ((B ∆ leftTranslate C s).card : ℝ) ≤ ((B ∆ leftTranslate B s).card : ℝ) +
        ((leftTranslate B s ∆ leftTranslate C s).card : ℝ) := by
      exact_mod_cast card_symmDiff_triangle B (leftTranslate B s) (leftTranslate C s)
    have hDiff : ((C ∆ leftTranslate C s).card : ℝ) ≤ 8 * b / η + b := by
      exact (hT₁.trans (add_le_add hD₂ (hT₂.trans (add_le_add hD₀ hD₁)))).trans_eq (by ring)
    have hU : ((C ∆ leftTranslate C s).card : ℝ) * M < n := calc
      _ ≤ (8 * (b : ℝ) / η + b) * M := mul_le_mul_of_nonneg_right hDiff (by positivity)
      _ ≤ (8 * (ε * n) / η + ε * n) * M := mul_le_mul_of_nonneg_right
        (add_le_add (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hSparse (by norm_num)) hη.le) hSparse) (by positivity)
      _ = ((8 * ε / η + ε) * M) * n := by ring
      _ < _ := by simpa only [one_mul] using mul_lt_mul_of_pos_right hRound hn
    by_contra! he
    have hK : (Fintype.card K : ℝ) ≤ (C ∆ leftTranslate C s).card := by
      exact_mod_cast card_subgroup_le_rounded_difference K B s (Ne.symm he)
    exact hU.not_ge (hIndex'.trans (by simpa only [mul_comm] using mul_le_mul_of_nonneg_left hK (by positivity : 0 ≤ M)))
  exact hProper (eq_univ_of_leftTranslate_fixed S C hGen hC hFixed)

end FiniteGroup

/-- The positive ordinary expansion constant depends only on the
small-set threshold and expansion constant. -/
theorem exists_uniform_CayleyExpansion_of_smallSets {θ η : ℝ} (hθ : 0 < θ) (hHalf : θ ≤ 1 / 2) (hη : 0 < η) :
    ∃ γ : ℝ, 0 < γ ∧ ∀ (G : Type) [Group G] [Fintype G] [DecidableEq G] (S : Finset G),
      Subgroup.closure (S : Set G) = ⊤ → HasSmallCayleyExpansion S θ η → HasCayleyExpansion S γ := by
  let ell := ⌈θ⁻¹⌉₊ + 1
  have hLc : ⌈θ⁻¹⌉₊ ≤ ell := Nat.le_succ _
  have he : θ⁻¹ ≤ (ell : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hLc)
  have hEll : 1 ≤ θ * (ell : ℝ) := by
    rw [← one_div] at he
    simpa only [mul_comm] using (div_le_iff₀ hθ).mp he
  let M := (2 : ℝ) ^ ell
  have hEllPos : (0 : ℝ) < ell := by exact_mod_cast Nat.succ_pos _
  have hR : 0 < (8 / η + 1) * M := by positivity
  let ε := min (η * θ / 16) (min (θ * η / (4 * (ell : ℝ) ^ 2)) (1 / (2 * ((8 / η + 1) * M))))
  have hε : 0 < ε := lt_min (by positivity) (lt_min (by positivity) (by positivity))
  have hPeriod : 4 * ε / η ≤ θ / 2 := by
    apply (div_le_iff₀ hη).mpr
    have h := (min_le_left _ _ : ε ≤ η * θ / 16)
    nlinarith only [h, mul_pos hη hθ]
  have hSig : 2 * (ell : ℝ) ^ 2 * ε / η ≤ θ := by
    apply (div_le_iff₀ hη).mpr
    have h : ε ≤ θ * η / (4 * (ell : ℝ) ^ 2) := (min_le_right _ _).trans (min_le_left _ _)
    have hp : 0 < 4 * (ell : ℝ) ^ 2 := by positivity
    nlinarith only [(le_div_iff₀ hp).mp h, mul_pos hη hθ]
  have hRound : (8 * ε / η + ε) * M < 1 := by
    have h : ε ≤ 1 / (2 * ((8 / η + 1) * M)) := (min_le_right _ _).trans (min_le_right _ _)
    have h' := (le_div_iff₀ (show 0 < 2 * ((8 / η + 1) * M) by positivity)).mp h
    have hh : (8 * ε / η + ε) * M ≤ 1 / 2 := by
      rw [show (8 * ε / η + ε) * M = ε * ((8 / η + 1) * M) by ring]
      linarith only [h']
    exact hh.trans_lt (by norm_num)
  refine ⟨min η ε, lt_min hη hε, fun G _ _ _ S hGen hSmall B hB => ?_⟩
  by_cases h : (B.card : ℝ) ≤ θ * Fintype.card G
  · exact (mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)).trans (hSmall B h)
  · have hLarge := large_Cayley_cut_of_smallSets S B hGen hθ hHalf hη hSmall ell hEll hPeriod hSig hRound
      (lt_of_not_ge h) hB
    calc
      _ ≤ ε * (B.card : ℝ) := mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)
      _ ≤ ε * Fintype.card G := mul_le_mul_of_nonneg_left (by exact_mod_cast Finset.card_le_univ B) hε.le
      _ ≤ _ := hLarge.le

end

end QLDPCEncoding
