import QLDPCEncoding.CongruenceAugmentation
import QLDPCEncoding.ImageRecursion
import QLDPCEncoding.QuotientRank
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Algebra.BigOperators.Intervals

/-!
# Summed image ranks on congruence seeds
-/

namespace QLDPCEncoding

noncomputable section

variable {V : Type*} [AddCommGroup V] [Module Bit V]

theorem imageRank_eq_zero_of_pow_eq_zero (K : Module.End Bit V) {p j : ℕ}
    (hK : K ^ p = 0) (hj : p ≤ j) : imageRank K j = 0 := by
  rw [show j = p + (j - p) by omega, imageRank, pow_add, hK, zero_mul, LinearMap.range_zero,
    finrank_bot]

theorem imageRank_finsum_eq_sum_range (K : Module.End Bit V) {p : ℕ}
    (hK : K ^ p = 0) :
    (∑ᶠ j, imageRank K j) = ∑ j ∈ Finset.range p, imageRank K j := by
  apply finsum_eq_sum_of_support_subset
  intro j hj
  rw [Finset.mem_coe, Finset.mem_range]
  by_contra! hp
  exact hj (imageRank_eq_zero_of_pow_eq_zero K hK hp)

theorem imageRank_finsum_le_of_pow_eq_zero [Module.Finite Bit V] (K : Module.End Bit V) {p : ℕ}
    (hK : K ^ p = 0) : (∑ᶠ j, imageRank K j) ≤ p * Module.finrank Bit V := by
  rw [imageRank_finsum_eq_sum_range K hK]
  calc
    _ ≤ ∑ _j ∈ Finset.range p, Module.finrank Bit V :=
      Finset.sum_le_sum fun j _ => LinearMap.finrank_range_le (K ^ j)
    _ = _ := by simp

theorem imageRank_sum_window_le_finsum (K : Module.End Bit V) {p : ℕ}
    (hK : K ^ p = 0) (a l : ℕ) :
    (∑ k ∈ Finset.range (l + 1), imageRank K (a + k)) ≤ ∑ᶠ j, imageRank K j := by
  let m := max p (a + l + 1)
  have hm : K ^ m = 0 := by
    rw [show m = p + (m - p) by have := le_max_left p (a + l + 1); omega, pow_add, hK, zero_mul]
  rw [imageRank_finsum_eq_sum_range K hm]
  calc
    _ = ∑ j ∈ Finset.Ico a (a + (l + 1)), imageRank K j := by
      rw [Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel_left]
    _ ≤ _ := by
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro j hj
        rw [Finset.mem_Ico] at hj
        exact Finset.mem_range.mpr (hj.2.trans_le (by unfold m; omega))
      · exact fun _ _ _ => Nat.zero_le _

private theorem imageRank_scaled_plateau [Module.Finite Bit V] (K : Module.End Bit V) (a b s A B : ℕ)
    (hb : 0 < b) (hstart : s ^ b ≤ A * imageRank K a)
    (hdrop : imageRank K a - imageRank K (a + 1) ≤ B * s ^ (b - 1))
    (l : ℕ) (hl : l ≤ s / (2 * A * B)) :
    s ^ b ≤ (2 * A) * imageRank K (a + l) := by
  have hsteps : l * (2 * A * B) ≤ s :=
    (Nat.mul_le_mul_right _ hl).trans (Nat.div_mul_le_self _ _)
  have hloss : (2 * A) * (l * (imageRank K a - imageRank K (a + 1))) ≤ s ^ b := calc
    _ ≤ (2 * A) * (l * (B * s ^ (b - 1))) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hdrop)
    _ = (l * (2 * A * B)) * s ^ (b - 1) := by ring
    _ ≤ s * s ^ (b - 1) := Nat.mul_le_mul_right _ hsteps
    _ = s ^ b := by rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ b)]
  have h := Nat.mul_le_mul_left (2 * A) (Nat.sub_le_iff_le_add.mp (imageRank_plateau K a l))
  rw [Nat.mul_add] at h
  have hstart' := Nat.mul_le_mul_left 2 hstart
  rw [← Nat.mul_assoc] at hstart'
  omega

private theorem imageRank_finsum_scaled_lower (K : Module.End Bit V) {p : ℕ} (hK : K ^ p = 0)
    (a l size scale s D : ℕ) (hcover : s ≤ D * (l + 1))
    (h : ∀ k ≤ l, size ≤ scale * imageRank K (a + k)) :
    s * size ≤ D * scale * ∑ᶠ j, imageRank K j := by
  have hwindow : (l + 1) * size ≤ scale * ∑ᶠ j, imageRank K j := calc
    _ = ∑ _k ∈ Finset.range (l + 1), size := by simp
    _ ≤ ∑ k ∈ Finset.range (l + 1), scale * imageRank K (a + k) :=
      Finset.sum_le_sum fun k hk => h k (Nat.le_of_lt_succ (Finset.mem_range.mp hk))
    _ = scale * ∑ k ∈ Finset.range (l + 1), imageRank K (a + k) := (Finset.mul_sum ..).symm
    _ ≤ _ := Nat.mul_le_mul_left _ (imageRank_sum_window_le_finsum K hK a l)
  calc
    _ ≤ (D * (l + 1)) * size := Nat.mul_le_mul_right _ hcover
    _ = D * ((l + 1) * size) := Nat.mul_assoc _ _ _
    _ ≤ D * (scale * (∑ᶠ j, imageRank K j)) := Nat.mul_le_mul_left _ hwindow
    _ = _ := (Nat.mul_assoc _ _ _).symm

section Quotient

variable {G I : Type*} [Group G] [Finite G] [Fintype I] [DecidableEq I] (E : Subgroup G)
  [E.Normal]

/-- Two quotient rank estimates give an interval of large ranks in both
actions and a lower bound on each total dimension sum. The quotient order
is `s^b`, and the drop is controlled on the scale `s^(b-1)`. -/
theorem quotient_imageRank_interval_and_sums (hG : IsPGroup 2 G)
    (K : Matrix I I (MonoidAlgebra Bit G)) (hK : K.map (augmentation (E := G)) = 0)
    (a b s A B : ℕ) (hb : 0 < b) (hA : 0 < A) (hB : 0 < B)
    (hsize : Nat.card (G ⧸ E) = s ^ b)
    (hstart : Nat.card (G ⧸ E) ≤ A * imageRank (regularLine (K.map (quotientAlgebra E))) a)
    (hdrop : imageRank (regularLine (K.map (quotientAlgebra E))) a -
      imageRank (regularLine (K.map (quotientAlgebra E))) (a + 1) ≤ B * s ^ (b - 1)) :
    let L := regularLine (K.map (quotientAlgebra E))
    let M := regularLine K
    let D := 2 * A * B
    (∀ l ≤ s / D, Nat.card (G ⧸ E) ≤ (2 * A) * imageRank L (a + l) ∧
        Nat.card G ≤ (2 * A) * imageRank M (a + l)) ∧
      s * Nat.card (G ⧸ E) ≤ D * (2 * A) * (∑ᶠ j, imageRank L j) ∧
      s * Nat.card G ≤ D * (2 * A) * (∑ᶠ j, imageRank M j) := by
  dsimp only
  let T := K.map (quotientAlgebra E)
  let L := regularLine T
  let M := regularLine K
  let D := 2 * A * B
  have hquot (l : ℕ) (hl : l ≤ s / D) : Nat.card (G ⧸ E) ≤ (2 * A) * imageRank L (a + l) := by
    rw [hsize] at hstart ⊢
    exact imageRank_scaled_plateau L a b s A B hb hstart hdrop l hl
  have hfull (l : ℕ) (hl : l ≤ s / D) : Nat.card G ≤ (2 * A) * imageRank M (a + l) := by
    have hL : L ^ (a + l) = regularLine (T ^ (a + l)) :=
      (map_pow regularLineHom T (a + l)).symm
    have hM : M ^ (a + l) = regularLine (K ^ (a + l)) :=
      (map_pow regularLineHom K (a + l)).symm
    have hscale : Nat.card E * imageRank L (a + l) ≤ imageRank M (a + l) := by
      simp only [imageRank]
      rw [hL, hM]
      exact regularLine_quotient_power_rank_le E (hG.to_subgroup E) K (a + l)
    calc
      Nat.card G = Nat.card E * Nat.card (G ⧸ E) := E.card_mul_index.symm
      _ ≤ Nat.card E * ((2 * A) * imageRank L (a + l)) :=
        Nat.mul_le_mul_left _ (hquot l hl)
      _ = (2 * A) * (Nat.card E * imageRank L (a + l)) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ hscale
  have hT : T.map (augmentation (E := G ⧸ E)) = 0 := by
    ext i j
    exact (quotientAlgebra_augmentation E (K i j)).trans (congrFun (congrFun hK i) j)
  have hGquot : IsPGroup 2 (G ⧸ E) := hG.of_surjective (QuotientGroup.mk' E) (QuotientGroup.mk'_surjective E)
  have hLzero : L ^ Nat.card (G ⧸ E) = 0 := by
    have h := congrArg regularLineHom (pow_card_eq_zero_of_augmentation hGquot T hT)
    rwa [map_pow, map_zero] at h
  have hMzero : M ^ Nat.card G = 0 := by
    have h := congrArg regularLineHom (pow_card_eq_zero_of_augmentation hG K hK)
    rwa [map_pow, map_zero] at h
  have hcover : s ≤ D * (s / D + 1) := by
    have hD : 0 < D := by dsimp only [D]; positivity
    have hmod := Nat.mod_lt s hD
    have hsplit := Nat.mod_add_div s D
    rw [Nat.mul_add, Nat.mul_one]
    omega
  exact ⟨fun l hl => ⟨hquot l hl, hfull l hl⟩,
    imageRank_finsum_scaled_lower L hLzero a _ _ _ s D hcover hquot,
    imageRank_finsum_scaled_lower M hMzero a _ _ _ s D hcover hfull⟩

end Quotient

namespace CongruenceSeed

/-- A zero-augmentation matrix on the congruence seed has total image rank
at most the augmentation length times the dimension of the regular line. -/
theorem seed_imageRank_finsum_le {I : Type*} [Fintype I] [DecidableEq I]
    (N t : ℕ) (K : Matrix I I (MonoidAlgebra Bit (Group (Fin (N + 1)) t)))
    (hK : K.map (augmentation (E := Group (Fin (N + 1)) t)) = 0) :
    (∑ᶠ j, imageRank (regularLine K) j) ≤
      (1 + ((N + 1) ^ 2 - 1) * (2 ^ t - 1)) *
        (Fintype.card I * Nat.card (Group (Fin (N + 1)) t)) := by
  classical
  let h := pow_eq_zero_of_augmentationIdeal_power K hK _ (congruence_augmentation_pow_eq_bot N t)
  have hL := congrArg regularLineHom h
  rw [map_pow, map_zero] at hL
  have hsum := imageRank_finsum_le_of_pow_eq_zero (regularLine K) hL
  simpa only [Module.finrank_fintype_fun_eq_card, Fintype.card_prod, Nat.card_eq_fintype_card] using hsum

end CongruenceSeed

end

end QLDPCEncoding
