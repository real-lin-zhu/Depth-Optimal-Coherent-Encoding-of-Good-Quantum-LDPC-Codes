import QLDPCEncoding.CutRank
import QLDPCEncoding.ConsecutiveBins
import QLDPCEncoding.XorLinearTreewidth

/-!
# Feedback rank for a banded solve

A union of consecutive bins exposes at most two block boundaries
per selected bin. A banded matrix can use only inner columns within
its bandwidth of those boundaries.
-/

namespace QLDPCEncoding

open QEC.Coding

noncomputable section

variable {N L : ℕ}

private theorem firstBlocks_card_le (start ell : ℕ) :
    (Finset.univ.filter fun k : Fin N => start ≤ k.val ∧ k.val < start + ell).card ≤ ell := by
  suffices (Finset.univ.filter fun k : Fin N => start ≤ k.val ∧ k.val < start + ell).card ≤ (Finset.range ell).card by
    simpa only [Finset.card_range] using this
  apply Finset.card_le_card_of_injOn (fun k : Fin N => k.val - start)
  · intro k hk
    obtain ⟨_, hle, hlt⟩ := Finset.mem_filter.mp hk
    apply Finset.mem_range.mpr
    change k.val - start < ell
    omega
  · intro a ha b hb he
    have ha' := (Finset.mem_filter.mp ha).2.1
    have hb' := (Finset.mem_filter.mp hb).2.1
    change a.val - start = b.val - start at he
    exact Fin.ext (by omega)

private theorem lastBlocks_card_le (finish ell : ℕ) :
    (Finset.univ.filter fun k : Fin N => k.val ≤ finish ∧ finish < k.val + ell).card ≤ ell := by
  suffices (Finset.univ.filter fun k : Fin N => k.val ≤ finish ∧ finish < k.val + ell).card ≤ (Finset.range ell).card by
    simpa only [Finset.card_range] using this
  apply Finset.card_le_card_of_injOn (fun k : Fin N => finish - k.val)
  · intro k hk
    obtain ⟨_, hle, hlt⟩ := Finset.mem_filter.mp hk
    apply Finset.mem_range.mpr
    change finish - k.val < ell
    omega
  · intro a ha b hb he
    have ha' := (Finset.mem_filter.mp ha).2.1
    have hb' := (Finset.mem_filter.mp hb).2.1
    change finish - a.val = finish - b.val at he
    exact Fin.ext (by omega)

private def binInnerBoundary (tag : Fin N → Fin L) (ell : ℕ) (b : Fin L) : Finset (Fin N) := by
  classical
  let bin := Finset.univ.filter fun k => tag k = b
  exact if h : bin.Nonempty then
    (Finset.univ.filter fun k : Fin N => (bin.min' h).val ≤ k.val ∧ k.val < (bin.min' h).val + ell) ∪
    (Finset.univ.filter fun k : Fin N => k.val ≤ (bin.max' h).val ∧ (bin.max' h).val < k.val + ell)
    else ∅

private theorem binInnerBoundary_card_le (tag : Fin N → Fin L) (ell : ℕ) (b : Fin L) :
    (binInnerBoundary tag ell b).card ≤ 2 * ell := by
  classical
  by_cases hb : (Finset.univ.filter fun k => tag k = b).Nonempty
  · rw [binInnerBoundary, dif_pos hb]
    exact (Finset.card_union_le _ _).trans ((Nat.add_le_add (firstBlocks_card_le _ _)
      (lastBlocks_card_le _ _)).trans_eq (by omega))
  · simp [binInnerBoundary, hb]

private theorem mem_binInnerBoundary_of_near_other_bin (tag : Fin N → Fin L)
    (hmono : Monotone tag) (ell : ℕ) (x y : Fin N) (hxy : tag x ≠ tag y)
    (hleft : x.val ≤ y.val + ell) (hright : y.val ≤ x.val + ell) :
    x ∈ binInnerBoundary tag ell (tag x) := by
  classical
  let bin := Finset.univ.filter fun k => tag k = tag x
  have hx : x ∈ bin := Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
  let hbin : bin.Nonempty := ⟨x, hx⟩
  let lo := bin.min' hbin
  let hi := bin.max' hbin
  have hlo : lo ≤ x := Finset.min'_le bin x hx
  have hhi : x ≤ hi := Finset.le_max' bin x hx
  have htlo : tag lo = tag x := (Finset.mem_filter.mp (Finset.min'_mem bin hbin)).2
  have hthi : tag hi = tag x := (Finset.mem_filter.mp (Finset.max'_mem bin hbin)).2
  unfold binInnerBoundary
  rw [dif_pos hbin]
  rcases le_total y x with hyx | hxy'
  · have hy : y < lo := by
      by_contra! hle
      have h₁ := hmono hle
      have h₂ := hmono hyx
      rw [htlo] at h₁
      exact hxy (le_antisymm h₁ h₂)
    have hy' : y.val < lo.val := hy
    have hcap : x.val < lo.val + ell := by omega
    exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlo, hcap⟩)
  · have hy : hi < y := by
      by_contra! hle
      have h₁ := hmono hxy'
      have h₂ := hmono hle
      rw [hthi] at h₂
      exact hxy (le_antisymm h₁ h₂)
    have hy' : hi.val < y.val := hy
    have hcap : hi.val < x.val + ell := by omega
    exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hhi, hcap⟩)

variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

/-- The banded part contributes at most two intervals of `ell` blocks
per selected consecutive bin to a matched coordinate cut. -/
theorem banded_cutRank_le (D : Bits I →ₗ[Bit] Bits I) (block : I → Fin N) (tag : Fin N → Fin L)
    (hmono : Monotone tag) (chosen : Finset (Fin L)) (ell a : ℕ)
    (hsize : ∀ k, (Finset.univ.filter fun i => block i = k).card ≤ a)
    (hband : ∀ o i, (block o).val + ell < (block i).val ∨ (block i).val + ell < (block o).val →
      D (Pi.single i 1) o = 0) :
    let region := Finset.univ.filter fun i => tag (block i) ∈ chosen
    cutRank D region region ≤ 2 * ell * chosen.card * a := by
  classical
  let region := Finset.univ.filter fun i => tag (block i) ∈ chosen
  let near := chosen.biUnion (binInnerBoundary tag ell)
  let active := near.biUnion (fun k => Finset.univ.filter fun i => block i = k)
  have hn : near.card ≤ 2 * ell * chosen.card := calc
    _ ≤ ∑ b ∈ chosen, (binInnerBoundary tag ell b).card := Finset.card_biUnion_le
    _ ≤ ∑ _b ∈ chosen, 2 * ell := Finset.sum_le_sum fun b _ => binInnerBoundary_card_le tag ell b
    _ = _ := by simp [Nat.mul_comm]
  have ha : active.card ≤ 2 * ell * chosen.card * a := calc
    _ ≤ ∑ k ∈ near, (Finset.univ.filter fun i => block i = k).card := Finset.card_biUnion_le
    _ ≤ ∑ _k ∈ near, a := Finset.sum_le_sum fun k _ => hsize k
    _ = near.card * a := by simp
    _ ≤ _ := Nat.mul_le_mul_right _ hn
  apply le_trans (cutRank_le_activeColumns D region active region ?_) ha
  intro i hi hin o ho
  have hit : tag (block i) ∈ chosen := (Finset.mem_filter.mp hi).2
  have hot : tag (block o) ∉ chosen := fun h => ho (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
  by_contra hne
  have hdist := not_or.mp (fun h => hne (hband o i h))
  have hnear : block i ∈ near := Finset.mem_biUnion.mpr ⟨tag (block i), hit,
    mem_binInnerBoundary_of_near_other_bin tag hmono ell (block i) (block o)
      (fun h => hot (h ▸ hit)) (le_of_not_gt hdist.1) (le_of_not_gt hdist.2)⟩
  exact hin (Finset.mem_biUnion.mpr ⟨block i, hnear, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩)

/-- A banded-plus-feedback solve with consecutive balanced bins
obeys the finite feedback-rank lower bound. -/
theorem feedback_rank_of_consecutive_bins
    (M : Bits I ≃ₗ[Bit] Bits I) (D E C : Bits I →ₗ[Bit] Bits I)
    (W : Bits J →ₗ[Bit] Bits I) (hM : M.toLinearMap = D + E)
    (block : I → Fin N) (tag : Fin N → Fin L) (hmono : Monotone tag)
    (ell a b c v d : ℕ) (hv : v ≤ L)
    (he : Module.finrank Bit E.range ≤ b)
    (hC : ∀ i, HammingWeight (C (Pi.single i 1)) ≤ c)
    (hW : ∀ j, HammingWeight (W (Pi.single j 1)) ≤ v)
    (hsize : ∀ k, (Finset.univ.filter fun i => block i = k).card ≤ a)
    (hbins : ∀ t, (Finset.univ.filter fun i => tag (block i) = t).card ≤ Fintype.card I / L + a)
    (hband : ∀ o i, (block o).val + ell < (block i).val ∨ (block i).val + ell < (block o).val →
      D (Pi.single i 1) o = 0)
    (hd : ∀ z : Bits J, z ≠ 0 → d ≤ HammingWeight z + HammingWeight (C (M.symm (W z)))) :
    min (Fintype.card J ⌈/⌉ L.choose v) (d - c * v * (Fintype.card I / L + a) - 1) ≤
      b + 2 * ell * v * a := by
  classical
  let touched (j : J) := (hammingSupport (W (Pi.single j 1))).image (tag ∘ block)
  obtain ⟨chosen, hcount, hloadCount⟩ := exists_capturing_bins touched hv
    (fun j => Finset.card_image_le.trans (hW j))
  let region := Finset.univ.filter fun i => tag (block i) ∈ chosen
  let loads := Finset.univ.filter fun j => touched j ⊆ chosen
  have hload : ∀ j ∈ loads, ∀ i ∉ region, W (Pi.single j 1) i = 0 := by
    intro j hj i hi
    by_contra hn
    have ht : tag (block i) ∈ touched j :=
      Finset.mem_image_of_mem _ (by simpa [hammingSupport] using hn)
    exact hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2 ht⟩)
  have hout : region.card ≤ v * (Fintype.card I / L + a) := calc
    _ = ∑ t ∈ chosen, (Finset.univ.filter fun i => tag (block i) = t).card :=
      (Finset.sum_card_fiberwise_eq_card_filter Finset.univ chosen (tag ∘ block)).symm
    _ ≤ ∑ _t ∈ chosen, (Fintype.card I / L + a) := Finset.sum_le_sum fun t _ => hbins t
    _ = _ := by simp [hcount]
  have hcut : cutRank M.toLinearMap region region ≤ b + 2 * ell * v * a := by
    rw [hM]
    have hD := banded_cutRank_le D block tag hmono chosen ell a hsize hband
    change cutRank D region region ≤ 2 * ell * chosen.card * a at hD
    rw [hcount] at hD
    exact (cutRank_add_le D E region region).trans
      ((Nat.add_le_add hD ((cutRank_le_finrank E region region).trans he)).trans_eq (Nat.add_comm _ _))
  refine (min_le_min hloadCount ?_).trans (feedback_rank_of_cut M C W region loads c _ d hC hload hcut hd)
  have hc := Nat.mul_le_mul_left c hout
  rw [Nat.mul_assoc]
  omega

/-- The banded feedback lower bound for the literal change of
equations and parity coordinates. Consecutive bins are constructed
from the ordered block weights. -/
theorem feedback_rank_after_sparse_changes
    (M P C : Bits I ≃ₗ[Bit] Bits I) (D E : Bits I →ₗ[Bit] Bits I)
    (W : Bits J →ₗ[Bit] Bits I) (hM : (C.trans (M.trans P)).toLinearMap = D + E)
    (block : I → Fin N) (ell a b c v d : ℕ) (hL : 0 < L) (hv : v ≤ L) (hLq : L ≤ Fintype.card I)
    (he : Module.finrank Bit E.range ≤ b)
    (hC : ∀ i, HammingWeight (C (Pi.single i 1)) ≤ c)
    (hW : ∀ j, HammingWeight (P (W (Pi.single j 1))) ≤ v)
    (hsize : ∀ k, (Finset.univ.filter fun i => block i = k).card ≤ a)
    (hband : ∀ o i, (block o).val + ell < (block i).val ∨ (block i).val + ell < (block o).val →
      D (Pi.single i 1) o = 0)
    (hd : ∀ z : Bits J, z ≠ 0 → d ≤ HammingWeight z + HammingWeight (M.symm (W z))) :
    min (Fintype.card J ⌈/⌉ L.choose v) (d - c * v * (Fintype.card I / L + a) - 1) ≤
      b + 2 * ell * v * a := by
  classical
  let weight (k : Fin N) := (Finset.univ.filter fun i => block i = k).card
  have hweight : ∑ k, weight k = Fintype.card I := by
    simpa [weight] using Finset.sum_card_fiberwise_eq_card_filter Finset.univ Finset.univ block
  obtain ⟨tag, hmono, hbins⟩ := exists_consecutive_balanced_bins weight (Fintype.card I) L a hL hLq hweight.le hsize
  have hsize' (t : Fin L) : (Finset.univ.filter fun i => tag (block i) = t).card ≤ Fintype.card I / L + a := by
    simpa [weight, Finset.sum_card_fiberwise_eq_card_filter] using hbins t
  apply feedback_rank_of_consecutive_bins (C.trans (M.trans P)) D E C.toLinearMap (P.toLinearMap.comp W)
    hM block tag hmono ell a b c v d hv he hC hW hsize hsize' hband
  intro z hz
  simpa [LinearEquiv.trans_symm, LinearEquiv.trans_apply] using hd z hz

/-- With a fixed number of bins and proportional distance and load
count, sublinear block size gives a linear feedback-rank bound. The
small-block hypotheses are explicit at each size. -/
theorem feedback_rank_of_linear_scales (g q m c v ell a b d L : ℕ)
    (B δ qMin : ℝ) (hδ : 0 < δ) (hqMin : 0 < qMin) (hL : 0 < L) (hv : v ≤ L)
    (hq : (q : ℝ) ≤ B * g) (hm : qMin * g ≤ m) (hd : δ * g ≤ d) (hg : 4 ≤ δ * g)
    (hbin : B * ((c * v : ℕ) : ℝ) / (L : ℝ) ≤ δ / 4)
    (hblock : ((c * v * a : ℕ) : ℝ) ≤ δ * g / 4)
    (hboundary : ((2 * ell * v * a : ℕ) : ℝ) ≤ min (qMin / (2 : ℝ) ^ L) (δ / 4) / 2 * g)
    (hfeedback : min (m ⌈/⌉ L.choose v) (d - c * v * (q / L + a) - 1) ≤ b + 2 * ell * v * a) :
    0 < min (qMin / (2 : ℝ) ^ L) (δ / 4) / 2 ∧
      min (qMin / (2 : ℝ) ^ L) (δ / 4) / 2 * g ≤ b := by
  let k := min (qMin / (2 : ℝ) ^ L) (δ / 4)
  have hload := captured_load_scale_lower_bound g m v L qMin hm hv
  have hcost := bin_cost_scale_bound g q (c * v) L B δ hL hq hbin
  let cost := c * v * (q / L + a) + 1
  have hcostR : (cost : ℝ) + δ * g / 4 ≤ d := by
    simp only [cost, Nat.mul_add, Nat.cast_add, Nat.cast_one, Nat.cast_mul] at hcost hblock ⊢
    linarith only [hcost, hblock, hg, hd]
  have hcost_le : cost ≤ d := by
    have hh : (cost : ℝ) ≤ d := (le_add_of_nonneg_right (show 0 ≤ δ * g / 4 by positivity)).trans hcostR
    exact_mod_cast hh
  have hdLeft : δ * g / 4 ≤ ((d - c * v * (q / L + a) - 1 : ℕ) : ℝ) := by
    rw [Nat.sub_sub, Nat.cast_sub hcost_le]
    linarith only [hcostR]
  have hmin : k * g ≤ ((min (m ⌈/⌉ L.choose v) (d - c * v * (q / L + a) - 1) : ℕ) : ℝ) := by
    rw [Nat.cast_min, le_min_iff]
    exact ⟨(mul_le_mul_of_nonneg_right (min_le_left _ _) (Nat.cast_nonneg g)).trans hload,
      (mul_le_mul_of_nonneg_right (min_le_right _ _) (Nat.cast_nonneg g)).trans
        (by simpa only [div_mul_eq_mul_div] using hdLeft)⟩
  have hfeedbackR : k * g ≤ (b : ℝ) + ((2 * ell * v * a : ℕ) : ℝ) :=
    hmin.trans (by exact_mod_cast hfeedback)
  change ((2 * ell * v * a : ℕ) : ℝ) ≤ k / 2 * g at hboundary
  change 0 < k / 2 ∧ k / 2 * g ≤ b
  exact ⟨by dsimp [k]; positivity, by linarith only [hfeedbackR, hboundary]⟩

end

end QLDPCEncoding
