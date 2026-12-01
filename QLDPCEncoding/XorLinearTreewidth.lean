import QLDPCEncoding.TreeBagWidth

/-!
# Linear lower bound on inverse-circuit treewidth

For a fixed bound on load weight, the bin size can be fixed while
the separator target weight grows linearly in the group order.
-/

namespace QLDPCEncoding

open QEC.Coding

noncomputable section

theorem exists_treewidth_bin_size (vMax : ℕ) {B δ : ℝ} (hB : 0 < B) (hδ : 0 < δ) :
    ∃ L : ℕ, 0 < L ∧ vMax ≤ L ∧ B * vMax / (L : ℝ) ≤ δ / 4 := by
  obtain ⟨k, hk⟩ := exists_nat_ge (4 * B * vMax / δ)
  let L := max (vMax + 1) k
  have hL : 0 < L := (Nat.succ_pos vMax).trans_le (le_max_left _ _)
  have hkL : (k : ℝ) ≤ L := by exact_mod_cast le_max_right (vMax + 1) k
  have hbound : 4 * B * vMax ≤ (L : ℝ) * δ := (div_le_iff₀ hδ).mp (hk.trans hkL)
  refine ⟨L, hL, (Nat.le_succ vMax).trans (le_max_left _ _), ?_⟩
  apply (div_le_iff₀ (by exact_mod_cast hL : (0 : ℝ) < L)).mpr
  linarith only [hbound]

/-- The counting bound for captured loads, expressed at a linear scale. -/
theorem captured_load_scale_lower_bound (g m v L : ℕ) (qMin : ℝ)
    (hq : qMin * g ≤ m) (hv : v ≤ L) :
    (qMin / (2 : ℝ) ^ L) * g ≤ ((m ⌈/⌉ L.choose v : ℕ) : ℝ) := by
  let k := m ⌈/⌉ L.choose v
  have hk : (m : ℝ) ≤ (L.choose v : ℝ) * (k : ℝ) := by
    have hnat := le_smul_ceilDiv (b := m) (Nat.choose_pos hv)
    change m ≤ L.choose v * k at hnat
    exact_mod_cast hnat
  have hpow : (L.choose v : ℝ) ≤ (2 : ℝ) ^ L := by exact_mod_cast Nat.choose_le_two_pow L v
  rw [div_mul_eq_mul_div]
  apply (div_le_iff₀ (by positivity : 0 < (2 : ℝ) ^ L)).mpr
  exact hq.trans (hk.trans (by simpa only [mul_comm] using mul_le_mul_of_nonneg_right hpow (Nat.cast_nonneg k)))

/-- The floor in an average bin size can only reduce the coordinate cost. -/
theorem bin_cost_scale_bound (g q v L : ℕ) (B δ : ℝ) (hL : 0 < L)
    (hq : (q : ℝ) ≤ B * g) (hbin : B * v / (L : ℝ) ≤ δ / 4) :
    (v : ℝ) * ((q / L : ℕ) : ℝ) ≤ δ * g / 4 := by
  have hLr : 0 < (L : ℝ) := by exact_mod_cast hL
  have hfloor : ((q / L : ℕ) : ℝ) ≤ (q : ℝ) / L := by
    apply (le_div_iff₀ hLr).mpr
    exact_mod_cast Nat.div_mul_le_self q L
  calc
    _ ≤ (v : ℝ) * ((q : ℝ) / L) := mul_le_mul_of_nonneg_left hfloor (Nat.cast_nonneg _)
    _ ≤ (v : ℝ) * (B * g / L) :=
      mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hq hLr.le) (Nat.cast_nonneg _)
    _ = (B * v / L) * g := by ring
    _ ≤ _ := by simpa only [div_mul_eq_mul_div] using mul_le_mul_of_nonneg_right hbin (Nat.cast_nonneg g)

/-- The same fixed bin size and proportional piece size give linear
load capacity and at most half the distance budget in outputs. -/
theorem sparse_cut_scale_bounds (g q m v vMax L : ℕ) (B δ qMin : ℝ)
    (hδ : 0 < δ) (hm : (q : ℝ) ≤ B * g) (hq : qMin * g ≤ m)
    (hL : 0 < L) (hv : v ≤ vMax) (hvL : vMax ≤ L)
    (hbin : B * vMax / (L : ℝ) ≤ δ / 4) :
    let c := δ / (4 * ((vMax : ℝ) + 1))
    let s := ⌊c * g⌋₊
    (qMin / (2 : ℝ) ^ L) * g ≤ ((m ⌈/⌉ L.choose v : ℕ) : ℝ) ∧
      ((v * (q / L + s) : ℕ) : ℝ) ≤ δ * g / 2 ∧ c * g ≤ (s : ℝ) + 1 := by
  let c := δ / (4 * ((vMax : ℝ) + 1))
  let s := ⌊c * g⌋₊
  have hc : 0 < c := by dsimp [c]; positivity
  have hvr : (v : ℝ) ≤ vMax := by exact_mod_cast hv
  have hs : (s : ℝ) ≤ c * g := Nat.floor_le (by positivity)
  have hvTimes (x : ℝ) (hx : 0 ≤ x) : (v : ℝ) * x ≤ (vMax : ℝ) * x :=
    mul_le_mul_of_nonneg_right hvr hx
  have hloadCount := captured_load_scale_lower_bound g m v L qMin hq (hv.trans hvL)
  have hbinCost := (hvTimes _ (Nat.cast_nonneg _)).trans (bin_cost_scale_bound g q vMax L B δ hL hm hbin)
  have hpieceCost : (v : ℝ) * (s : ℝ) ≤ δ * g / 4 := by
    calc
      _ ≤ ((vMax : ℝ) + 1) * (s : ℝ) :=
        (hvTimes _ (by positivity)).trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
      _ ≤ ((vMax : ℝ) + 1) * (c * g) := mul_le_mul_of_nonneg_left hs (by positivity)
      _ = _ := by dsimp [c]; field_simp
  refine ⟨hloadCount, ?_, (Nat.lt_floor_add_one _).le⟩
  change ((v * (q / L + s) : ℕ) : ℝ) ≤ _
  push_cast
  rw [mul_add]
  linarith only [hbinCost, hpieceCost]

namespace XorSignalCircuit

variable {I O V J T : Type} [Fintype I] [Fintype O] [Fintype V] [Fintype J] [Fintype T]
    [DecidableEq I] [DecidableEq O] [DecidableEq V] [DecidableEq J] [DecidableEq T]
    (C : XorSignalCircuit I O V)

/-- A uniform bound on load weight, an upper bound linear in `g` on
the number of outputs, and linear lower bounds on the number of loads
and the systematic distance force linear width. -/
theorem treewidth_linear_bound (W : Bits J →ₗ[Bit] Bits I) (D : GraphTreeDecomposition C.signalGraph T)
    (g d v vMax L w : ℕ) (B δ qMin : ℝ) (hB : 0 < B) (hδ : 0 < δ) (hqMin : 0 < qMin)
    (hm : (Fintype.card O : ℝ) ≤ B * g) (hq : qMin * g ≤ Fintype.card J)
    (hdim : δ * g ≤ d) (hsmall : 4 ≤ δ * g) (hL : 0 < L) (hv : v ≤ vMax) (hvL : vMax ≤ L)
    (hbin : B * vMax / (L : ℝ) ≤ δ / 4) (hw : ∀ t, (D.bag t).card ≤ w + 1)
    (hload : ∀ j, HammingWeight (W (Pi.single j 1)) ≤ v)
    (hd : ∀ z : Bits J, z ≠ 0 → d ≤ HammingWeight z + HammingWeight (C.outputMap (W z))) :
    (δ / (4 * ((vMax : ℝ) + 1)) * min (qMin / (2 : ℝ) ^ L) (δ / 4) / B) * g ≤
      (w : ℝ) + 1 := by
  let c := δ / (4 * ((vMax : ℝ) + 1))
  let a := min (qMin / (2 : ℝ) ^ L) (δ / 4)
  let s := ⌊c * g⌋₊
  have hc : 0 < c := by dsimp [c]; positivity
  have ha : 0 < a := by dsimp [a]; positivity
  have hg : 0 < (g : ℝ) := by
    by_contra! h
    linarith only [mul_nonpos_of_nonneg_of_nonpos hδ.le h, hsmall]
  obtain ⟨hloadCount, hout, hsAdd⟩ :=
    sparse_cut_scale_bounds g (Fintype.card O) (Fintype.card J) v vMax L B δ qMin hδ hm hq hL hv hvL hbin
  let cost := v * (Fintype.card O / L + s) + 1
  have hcost : (cost : ℝ) + δ * g / 4 ≤ (d : ℝ) := by
    simp only [cost, Nat.cast_add, Nat.cast_one]
    linarith only [hout, hsmall, hdim]
  have hdCost : cost ≤ d := by
    have hh : (cost : ℝ) ≤ (d : ℝ) := (le_add_of_nonneg_right (show 0 ≤ δ * g / 4 by positivity)).trans hcost
    exact_mod_cast hh
  have hdLeft : δ * g / 4 ≤ ((d - v * (Fintype.card O / L + s) - 1 : ℕ) : ℝ) := by
    rw [Nat.sub_sub, Nat.cast_sub hdCost]
    linarith only [hcost]
  have hmin : a * g ≤ ((min (Fintype.card J ⌈/⌉ L.choose v) (d - v * (Fintype.card O / L + s) - 1) : ℕ) : ℝ) := by
    rw [Nat.cast_min, le_min_iff]
    exact ⟨(mul_le_mul_of_nonneg_right (min_le_left _ _) hg.le).trans hloadCount,
      (mul_le_mul_of_nonneg_right (min_le_right _ _) hg.le).trans (by simpa only [div_mul_eq_mul_div] using hdLeft)⟩
  have hWidth := C.treewidth_finite_bound W D d s v L w hL (hv.trans hvL) hw hload hd
  have hWidthR : ((s : ℝ) + 1) *
      ((min (Fintype.card J ⌈/⌉ L.choose v) (d - v * (Fintype.card O / L + s) - 1) : ℕ) : ℝ) ≤
        ((w : ℝ) + 1) * (Fintype.card O : ℝ) := by exact_mod_cast hWidth
  have hprod : ((c * a) * g) * g ≤ (((w : ℝ) + 1) * B) * g := calc
    _ = (c * g) * (a * g) := by ring
    _ ≤ _ := (mul_le_mul hsAdd hmin (by positivity) (by positivity)).trans
      (hWidthR.trans ((mul_le_mul_of_nonneg_left hm (by positivity)).trans_eq (by ring)))
  change (c * a / B) * g ≤ (w : ℝ) + 1
  rw [div_mul_eq_mul_div]
  apply (div_le_iff₀ hB).mpr
  exact le_of_mul_le_mul_right hprod hg

end XorSignalCircuit

end

end QLDPCEncoding
