import QLDPCEncoding.NativePivotCutPacking

/-!
# Small sets expand in the selected native Cayley graph
-/

namespace QLDPCEncoding

noncomputable section

/-- The number of bins and two positive expansion scales depend only
on the local parameters and the relative systematic distance. -/
theorem exists_nativePivot_smallSetScales {degree rows : ℕ} {δ : ℝ}
    (hRows : 0 < rows) (hFree : 2 * rows < degree) (hδ : 0 < δ) :
    let v := nativeFreeLoadWeight degree rows
    ∃ (ell : ℕ) (θ ε : ℝ),
      0 < ell ∧ v ≤ ell ∧ 0 < θ ∧ θ ≤ 1 / 2 ∧ 0 < ε ∧
      (v : ℝ) * rows ≤ (δ / 4) * ell ∧ (v : ℝ) * rows * θ ≤ δ / 4 ∧
      ε = min (((degree - 2 * rows : ℕ) : ℝ) / (ell.choose v : ℝ)) (δ / 4) / rows := by
  let v := nativeFreeLoadWeight degree rows
  let f := degree - 2 * rows
  have hf : 0 < f := Nat.sub_pos_of_lt hFree
  have hv : 0 < v := Nat.mul_pos (Nat.mul_pos hRows hf) (by omega)
  have hR : (0 : ℝ) < rows := by exact_mod_cast hRows
  have hV : (0 : ℝ) < v := by exact_mod_cast hv
  let ell := v + ⌈4 * ((v : ℝ) * rows) / δ⌉₊
  have hle : v ≤ ell := Nat.le_add_right _ _
  have hLc : ⌈4 * ((v : ℝ) * rows) / δ⌉₊ ≤ ell := Nat.le_add_left _ _
  have hL : (4 * ((v : ℝ) * rows) / δ) ≤ (ell : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast hLc)
  have hBin : (v : ℝ) * rows ≤ (δ / 4) * ell := by
    have h := (div_le_iff₀ hδ).mp hL
    linarith only [h]
  let θ := min (1 / 2) (δ / (4 * ((v : ℝ) * rows)))
  have hθ : 0 < θ := lt_min (by norm_num) (div_pos hδ (by positivity))
  have hTheta : (v : ℝ) * rows * θ ≤ δ / 4 := by
    have hh := (le_div_iff₀ (show 0 < 4 * ((v : ℝ) * rows) by positivity)).mp (min_le_right _ _ : θ ≤ _)
    linarith only [hh]
  let ε := min ((f : ℝ) / (ell.choose v : ℝ)) (δ / 4) / rows
  have hChoose : (0 : ℝ) < ell.choose v := by exact_mod_cast Nat.choose_pos hle
  have hε : 0 < ε := div_pos (lt_min (div_pos (by exact_mod_cast hf) hChoose) (by positivity)) hR
  exact ⟨ell, θ, ε, hv.trans_le hle, hle, hθ, min_le_left _ _, hε, hBin, hTheta, rfl⟩

namespace SystematicNativePivot

open QEC.Coding

variable {A J G : Type} [Group G] [Fintype A] [Fintype J] [Fintype G]
  [DecidableEq A] [DecidableEq J] [DecidableEq G]
  {L : PairedLabels A G} {H : Matrix J A Bit} (P : SystematicNativePivot L H) (base : P.selectedPivotLabels)

local notation "K" => P.selectedPivotSubgroup base
local notation "v" => nativeFreeLoadWeight (Fintype.card A) (Fintype.card J)
local notation "r" => Fintype.card J
local notation "f" => (Fintype.card A - 2 * Fintype.card J : ℕ)
local notation "g" => Fintype.card G

set_option maxHeartbeats 1500000 in
/-- At fixed local parameters, a small subset of the selected subgroup
must have positive directed edge expansion. The proof uses the literal
free loads and matched forward and inverse cuts on the ambient block. -/
theorem selectedPivot_smallSetExpansion (side : PivotSide) {δ θ ε : ℝ}
    (S : NativePivotScales P side δ) (hLarge : 4 ≤ δ * (g : ℝ))
    {ell : ℕ} (hEll : 0 < ell) (hv : v ≤ ell) (hθ : 0 ≤ θ)
    (hBin : (v : ℝ) * r ≤ (δ / 4) * ell) (hTheta : (v : ℝ) * r * θ ≤ δ / 4)
    (hε : ε = min ((f : ℝ) / (ell.choose v : ℝ)) (δ / 4) / r)
    [Fintype K] (B : Finset K) (hB : B.Nonempty) (hSmall : (B.card : ℝ) ≤ θ * Fintype.card K) :
    ε * B.card ≤ ((cayleyCrossings (P.selectedPivotGenerators base) B).card : ℝ) := by
  classical
  let e : K ↪ G := Function.Embedding.subtype fun x : G => x ∈ K
  let B₀ := B.map e
  let D := P.selectedPivotGenerators base
  let D₀ := D.map e
  let b := (cayleyCrossings D B).card
  have hB₀ : B₀.Nonempty := hB.map
  obtain ⟨color, hCover, hSplit⟩ := exists_smallCayleyPartition D₀ B₀ hB₀
  let crossings := (cayleyColorCrossings D₀ Finset.univ color).card
  have hCross : crossings * B.card ≤ g * b := by
    simpa only [crossings, B₀, Finset.card_map, b, D₀, e, D, card_cayleyCrossings_subgroup] using hSplit
  obtain ⟨V, loads, hV, hLoads, hLoad, hUpper⟩ := P.exists_nativePivot_matched_cut base B₀ color hCover hEll hv
  let d := P.inverseSystematicDistance side
  let p := cutRank (P.relativePivotMap base).toLinearMap V V
  have hUpper' : p ≤ r * crossings := hUpper
  have hLower : min loads.card (d - V.card - 1) ≤ p := by
    have he := cutRank_lower_bound (P.relativePivotMap base).symm.toLinearMap (P.relativeFreeLoad base)
      V V loads d hLoad (P.inverseSystematicDistance_le_relativeSolve side base)
    rw [matched_cutRank_eq] at he
    exact he
  have hG : (0 : ℝ) < g := by exact_mod_cast (Fintype.card_pos : 0 < g)
  have hJ : (0 : ℝ) < r := by exact_mod_cast S.rows_pos
  have hL : (0 : ℝ) < ell := by exact_mod_cast hEll
  have hK : (Fintype.card K : ℝ) ≤ g := by exact_mod_cast Fintype.card_le_of_injective e e.injective
  have hSmall' : (B.card : ℝ) ≤ θ * g := hSmall.trans (mul_le_mul_of_nonneg_left hK hθ)
  have hCell : (v : ℝ) * (r : ℝ) * B.card ≤ δ * g / 4 := calc
    _ ≤ (v : ℝ) * (r : ℝ) * (θ * g) := mul_le_mul_of_nonneg_left hSmall' (by positivity)
    _ = ((v : ℝ) * r * θ) * g := by ring
    _ ≤ (δ / 4) * g := mul_le_mul_of_nonneg_right hTheta hG.le
    _ = _ := by ring
  have hDiv : (((r * g / ell : ℕ) : ℝ) * ell) ≤ (r : ℝ) * g := by
    exact_mod_cast Nat.div_mul_le_self (r * g) ell
  have hBinSize : (v : ℝ) * (r * g / ell : ℕ) ≤ δ * g / 4 := by
    apply le_of_mul_le_mul_right _ hL
    calc
      _ = (v : ℝ) * (((r * g / ell : ℕ) : ℝ) * ell) := by ring
      _ ≤ (v : ℝ) * ((r : ℝ) * g) := mul_le_mul_of_nonneg_left hDiv (by positivity)
      _ = ((v : ℝ) * r) * g := by ring
      _ ≤ ((δ / 4) * ell) * g := mul_le_mul_of_nonneg_right hBin hG.le
      _ = _ := by ring
  have hV' : (V.card : ℝ) ≤ δ * g / 2 := by
    have ht : (V.card : ℝ) ≤ (v : ℝ) * (((r * g / ell : ℕ) : ℝ) + (r : ℝ) * B.card) := by
      exact_mod_cast (by simpa only [Fintype.card_prod, B₀, Finset.card_map] using hV :
        V.card ≤ v * (r * g / ell + r * B.card))
    rw [mul_add, ← mul_assoc (v : ℝ)] at ht
    linarith only [ht, hCell, hBinSize]
  have hd : δ * (g : ℝ) ≤ (d : ℝ) := S.distance_lower
  have hd' : V.card + 1 ≤ d := by
    exact_mod_cast (show (V.card : ℝ) + 1 ≤ d from by linarith only [hV', hLarge, hd])
  have hSlack : (δ / 4) * g ≤ ((d - V.card - 1 : ℕ) : ℝ) := by
    rw [Nat.sub_sub, Nat.cast_sub hd', Nat.cast_add, Nat.cast_one]
    linarith only [hV', hLarge, hd]
  have hDivCeil := (ceilDiv_le_iff_le_mul (Nat.choose_pos hv)).mp hLoads
  rw [Fintype.card_prod, P.card_lineFreeLabels] at hDivCeil
  have hLoadSize : ((f : ℝ) / ell.choose v) * g ≤ (loads.card : ℝ) := by
    have hp : (0 : ℝ) < ell.choose v := by exact_mod_cast Nat.choose_pos hv
    rw [div_mul_eq_mul_div]
    exact (div_le_iff₀ hp).mpr (by exact_mod_cast (hDivCeil.trans_eq (Nat.mul_comm _ _)))
  let c : ℝ := min ((f : ℝ) / ell.choose v) (δ / 4)
  have hMin : c * g ≤ (p : ℝ) := calc
    _ ≤ ((min loads.card (d - V.card - 1) : ℕ) : ℝ) := by
      rw [Nat.cast_min]
      exact le_min ((mul_le_mul_of_nonneg_right (min_le_left _ _) hG.le).trans hLoadSize)
        ((mul_le_mul_of_nonneg_right (min_le_right _ _) hG.le).trans hSlack)
    _ ≤ _ := by exact_mod_cast hLower
  have hP : (p : ℝ) ≤ (r : ℝ) * crossings := by exact_mod_cast hUpper'
  have hX : (crossings : ℝ) * B.card ≤ (g : ℝ) * b := by exact_mod_cast hCross
  have hResult : c * B.card ≤ (r : ℝ) * b := by
    apply le_of_mul_le_mul_right _ hG
    calc
      _ = (c * g) * B.card := by ring
      _ ≤ ((r : ℝ) * crossings) * B.card := mul_le_mul_of_nonneg_right (hMin.trans hP) (by positivity)
      _ = (r : ℝ) * ((crossings : ℝ) * B.card) := by ring
      _ ≤ (r : ℝ) * ((g : ℝ) * b) := mul_le_mul_of_nonneg_left hX hJ.le
      _ = _ := by ring
  rw [hε]
  change c / r * B.card ≤ b
  rw [div_mul_eq_mul_div]
  exact (div_le_iff₀ hJ).mpr (hResult.trans_eq (mul_comm _ _))

end SystematicNativePivot

end

end QLDPCEncoding
