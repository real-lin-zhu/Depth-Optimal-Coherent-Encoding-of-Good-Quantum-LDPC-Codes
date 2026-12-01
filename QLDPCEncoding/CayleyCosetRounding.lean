import QLDPCEncoding.CayleyApproximatePeriods

/-!
# Rounding a set to a union of right orbits of a subgroup
-/

namespace QLDPCEncoding

open scoped symmDiff

noncomputable section

variable {G : Type*} [Group G] [Fintype G] [DecidableEq G]

section Majority

variable (K : Subgroup G) [Fintype K]

private def cosetVotes (B : Finset G) (x : G) : Finset K :=
  Finset.univ.filter (fun k => x * k.val ∈ B)

def cosetMajority (B : Finset G) : Finset G :=
  Finset.univ.filter (fun x => Fintype.card K < 2 * (cosetVotes K B x).card)

private theorem mem_cosetMajority {B : Finset G} {x : G} :
    x ∈ cosetMajority K B ↔ Fintype.card K < 2 * (cosetVotes K B x).card := by
  simp [cosetMajority]

theorem cosetMajority_mul_mem (B : Finset G) (x : G) (k : K) :
    x * k.val ∈ cosetMajority K B ↔ x ∈ cosetMajority K B := by
  have h : (cosetVotes K B (x * k.val)).card = (cosetVotes K B x).card := by
    apply Finset.card_bijective (Equiv.mulLeft k) (Equiv.mulLeft k).bijective
    intro t
    simp only [cosetVotes, Finset.mem_filter, Finset.mem_univ, true_and]
    change (x * k.val) * t.val ∈ B ↔ x * (k.val * t.val) ∈ B
    rw [mul_assoc]
  rw [mem_cosetMajority, mem_cosetMajority, h]

private def disagreeingVotes (B : Finset G) (x : G) : Finset K :=
  Finset.univ.filter (fun k => decide (x ∈ B) ≠ decide (x * k.val ∈ B))

private theorem card_disagreeingVotes_of_error (B : Finset G) {x : G} (hx : x ∈ B ∆ cosetMajority K B) :
    Fintype.card K ≤ 2 * (disagreeingVotes K B x).card := by
  rcases Finset.mem_symmDiff.mp hx with ⟨hIn, hOut⟩ | ⟨hIn, hOut⟩
  · have he : disagreeingVotes K B x = (Finset.univ : Finset K).filter (fun k => x * k.val ∉ B) := by
      ext k
      simp [disagreeingVotes, hIn]
    have h := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset K)) (p := fun k => x * k.val ∈ B)
    rw [Finset.card_univ] at h
    change (cosetVotes K B x).card + _ = Fintype.card K at h
    have hn := not_lt.mp (fun hh => hOut ((mem_cosetMajority K).mpr hh))
    rw [he]
    omega
  · have he : disagreeingVotes K B x = cosetVotes K B x := by
      ext k
      simp [disagreeingVotes, cosetVotes, hOut]
    rw [he]
    exact ((mem_cosetMajority K).mp hIn).le

/-- If all translates by the subgroup are close, a majority on each
orbit gives a subgroup-invariant set within twice that error. -/
theorem card_symmDiff_cosetMajority_le (B : Finset G) (q : ℝ)
    (hNear : ∀ k : K, ((B ∆ rightTranslate B k.val).card : ℝ) ≤ q) :
    ((B ∆ cosetMajority K B).card : ℝ) ≤ 2 * q := by
  let E := B ∆ cosetMajority K B
  have hSwap : (∑ x : G, (disagreeingVotes K B x).card) = ∑ k : K,
      (B ∆ rightTranslate B k.val⁻¹).card := by
    unfold disagreeingVotes
    rw [sum_card_filter_swap Finset.univ Finset.univ (fun x (k : K) => decide (x ∈ B) ≠ decide (x * k.val ∈ B))]
    apply Finset.sum_congr rfl
    intro k _
    congr 1
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, ne_eq, decide_eq_decide, Finset.mem_symmDiff,
      mem_rightTranslate, inv_inv]
    tauto
  have hCounts : E.card * Fintype.card K ≤ 2 * ∑ k : K, (B ∆ rightTranslate B k.val⁻¹).card := calc
    _ = ∑ _x ∈ E, Fintype.card K := by simp only [Finset.sum_const, Nat.nsmul_eq_mul]
    _ ≤ ∑ x ∈ E, 2 * (disagreeingVotes K B x).card :=
      Finset.sum_le_sum (fun _ hx => card_disagreeingVotes_of_error K B hx)
    _ ≤ ∑ x : G, 2 * (disagreeingVotes K B x).card := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (by simp)
    _ = _ := by rw [← Finset.mul_sum, hSwap]
  have hReal : (E.card : ℝ) * Fintype.card K ≤ 2 * ∑ k : K, ((B ∆ rightTranslate B k.val⁻¹).card : ℝ) := by
    exact_mod_cast hCounts
  have hSum : (∑ k : K, ((B ∆ rightTranslate B k.val⁻¹).card : ℝ)) ≤ Fintype.card K * q := by
    calc
      _ ≤ ∑ _k : K, q := Finset.sum_le_sum (fun k _ => hNear k⁻¹)
      _ = _ := by simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hK : (0 : ℝ) < Fintype.card K := by exact_mod_cast Fintype.card_pos
  apply le_of_mul_le_mul_right _ hK
  calc
    _ ≤ 2 * (Fintype.card K * q) := hReal.trans (mul_le_mul_of_nonneg_left hSum (by norm_num))
    _ = _ := by ring

end Majority

def leftTranslate (B : Finset G) (s : G) : Finset G := B.map (Equiv.mulLeft s).toEmbedding

omit [Fintype G] [DecidableEq G] in
@[simp] theorem mem_leftTranslate {B : Finset G} {s x : G} :
    x ∈ leftTranslate B s ↔ s⁻¹ * x ∈ B := by
  rw [leftTranslate, Finset.mem_map]
  constructor
  · rintro ⟨y, hy, rfl⟩
    change s⁻¹ * (s * y) ∈ B
    simpa only [inv_mul_cancel_left] using hy
  · intro h
    exact ⟨s⁻¹ * x, h, by simp⟩

@[simp] theorem leftTranslate_one (B : Finset G) : leftTranslate B 1 = B := by
  ext x
  simp

theorem leftTranslate_leftTranslate (B : Finset G) (s t : G) :
    leftTranslate (leftTranslate B t) s = leftTranslate B (s * t) := by
  ext x
  simp [mul_inv_rev, mul_assoc]

theorem card_symmDiff_leftTranslate (B C : Finset G) (s : G) :
    (leftTranslate B s ∆ leftTranslate C s).card = (B ∆ C).card := by
  have he : leftTranslate B s ∆ leftTranslate C s = leftTranslate (B ∆ C) s := by
    ext x
    simp only [mem_leftTranslate, Finset.mem_symmDiff]
  rw [he, leftTranslate, Finset.card_map]

theorem card_symmDiff_leftMove_le (S B : Finset G) {s : G} (hs : s ∈ S) :
    (B ∆ leftTranslate B s).card ≤ (cayleyCrossings S B).card := by
  apply Finset.card_le_card_of_injOn (fun x => (s, s⁻¹ * x))
  · intro x hx
    apply mem_cayleyCrossings.mpr
    refine ⟨hs, ?_⟩
    change x ∈ B ∆ leftTranslate B s at hx
    simp only [Finset.mem_symmDiff, mem_leftTranslate] at hx
    simp only [mul_inv_cancel_left]
    tauto
  · intro x _ y _ he
    exact mul_left_cancel (congrArg Prod.snd he)

/-- Two distinct sets that agree along all subgroup orbits differ on
at least one full orbit. This applies to a rounded set and any left translate. -/
theorem card_subgroup_le_rounded_difference (K : Subgroup G) [Fintype K] (B : Finset G) (s : G)
    (h : cosetMajority K B ≠ leftTranslate (cosetMajority K B) s) :
    Fintype.card K ≤ (cosetMajority K B ∆ leftTranslate (cosetMajority K B) s).card := by
  let C := cosetMajority K B
  let E := C ∆ leftTranslate C s
  have he : E.Nonempty := by
    by_contra hEmpty
    apply h
    ext x
    have hn : x ∉ E := fun hx => hEmpty ⟨x, hx⟩
    simp only [E, Finset.mem_symmDiff] at hn
    tauto
  obtain ⟨x, hx⟩ := he
  have hSat (k : K) : x * k.val ∈ E ↔ x ∈ E := by
    simp only [E, Finset.mem_symmDiff, mem_leftTranslate, ← mul_assoc, C, cosetMajority_mul_mem]
  let f (k : K) : E := ⟨x * k.val, (hSat k).mpr hx⟩
  have hInj : Function.Injective f := fun a b hab =>
    Subtype.ext (mul_left_cancel (congrArg (fun y : E => y.val) hab))
  exact (Fintype.card_le_of_injective f hInj).trans_eq (Fintype.card_coe E)

end

end QLDPCEncoding
