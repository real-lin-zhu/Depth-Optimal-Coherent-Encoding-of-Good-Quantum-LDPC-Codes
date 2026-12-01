import QLDPCEncoding.XorLinearTreewidth
import QLDPCEncoding.XorRigidity

/-!
# Edit incidence across a tree decomposition

The output-weighted decomposition supplies the same cut and captured
loads for a perturbed inverse. A low-rank summand contributes its rank
to the cut budget before nonzero entries are charged to the batches.
-/

namespace QLDPCEncoding

open QEC.Coding

noncomputable section

/-- The exact batch budget forces the product lower bound when the
captured load count and the systematic distance grow linearly. -/
theorem rigidity_product_of_edit_budget (g m output p d e μ : ℕ) (a δ : ℝ)
    (ha : 0 < a) (hδ : 0 < δ) (hm : a * g ≤ m) (hd : δ * g ≤ d)
    (hout : (output : ℝ) ≤ δ * g / 2)
    (hbudget : (m / (p + 1)) * (d - output - p - 1) ≤ μ * e) :
    min (a * δ / (8 * ((μ : ℝ) + 1))) (min (a / 2) (δ / 4)) * (g : ℝ) ^ 2 ≤
      ((p : ℝ) + 1) * ((g : ℝ) + e) := by
  let k := p + 1
  let f := m / k
  let c := min (a * δ / (8 * ((μ : ℝ) + 1))) (min (a / 2) (δ / 4))
  have hk : 0 < k := Nat.succ_pos p
  have hbudget' : f * (d - (output + k)) ≤ μ * e := by
    have he : d - output - p - 1 = d - (output + k) := by dsimp [k]; omega
    simpa only [he] using hbudget
  have hcast : (k : ℝ) = (p : ℝ) + 1 := by simp [k]
  change c * (g : ℝ) ^ 2 ≤ _
  rw [← hcast]
  by_cases hsmall : (k : ℝ) ≤ a * g / 2 ∧ (k : ℝ) ≤ δ * g / 4
  · have hf : m ≤ k * f + k := by
      have h := Nat.mod_add_div m k
      have hm' := Nat.mod_lt m hk
      dsimp only [f]
      omega
    have hfR : (m : ℝ) ≤ (k : ℝ) * f + k := by exact_mod_cast hf
    have hcharged : a * g / 2 ≤ (k : ℝ) * f := by linarith only [hfR, hm, hsmall.1]
    have hcR : (output : ℝ) + k ≤ d := by
      linarith only [hout, hsmall.2, hd, mul_nonneg hδ.le (Nat.cast_nonneg g)]
    have hcN : output + k ≤ d := by exact_mod_cast hcR
    have hgap : δ * g / 4 ≤ ((d - (output + k) : ℕ) : ℝ) := by
      rw [Nat.cast_sub hcN, Nat.cast_add]
      linarith only [hout, hsmall.2, hd]
    have hbudgetR : (f : ℝ) * ((d - (output + k) : ℕ) : ℝ) ≤ (μ : ℝ) * e := by exact_mod_cast hbudget'
    have hcharged' : a * δ * (g : ℝ) ^ 2 / 8 ≤ ((μ : ℝ) + 1) * ((k : ℝ) * ((g : ℝ) + e)) := calc
      _ = (a * g / 2) * (δ * g / 4) := by ring
      _ ≤ ((k : ℝ) * f) * ((d - (output + k) : ℕ) : ℝ) :=
        mul_le_mul hcharged hgap (by positivity) (by positivity)
      _ = (k : ℝ) * ((f : ℝ) * ((d - (output + k) : ℕ) : ℝ)) := by ring
      _ ≤ (k : ℝ) * ((μ : ℝ) * e) := mul_le_mul_of_nonneg_left hbudgetR (Nat.cast_nonneg _)
      _ = (μ : ℝ) * ((k : ℝ) * e) := by ring
      _ ≤ _ := mul_le_mul (le_add_of_nonneg_right zero_le_one)
        (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (Nat.cast_nonneg g)) (Nat.cast_nonneg k))
        (by positivity) (by positivity)
    have hdiv : (a * δ / (8 * ((μ : ℝ) + 1))) * (g : ℝ) ^ 2 ≤ (k : ℝ) * ((g : ℝ) + e) := by
      rw [← div_div, div_mul_eq_mul_div]
      apply (div_le_iff₀ (by positivity)).mpr
      calc
        _ = a * δ * (g : ℝ) ^ 2 / 8 := by ring
        _ ≤ ((μ : ℝ) + 1) * ((k : ℝ) * ((g : ℝ) + e)) := hcharged'
        _ = _ := mul_comm _ _
    exact (mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg _)).trans hdiv
  · have hlarge : a * g / 2 < (k : ℝ) ∨ δ * g / 4 < (k : ℝ) := by
      by_cases h : (k : ℝ) ≤ a * g / 2
      · exact Or.inr (lt_of_not_ge fun hh => hsmall ⟨h, hh⟩)
      · exact Or.inl (lt_of_not_ge h)
    have hb : c * (g : ℝ) ≤ (k : ℝ) := by
      rcases hlarge with h | h
      · have hl : c * (g : ℝ) ≤ (a / 2) * (g : ℝ) :=
          mul_le_mul_of_nonneg_right ((min_le_right _ _).trans (min_le_left _ _)) (Nat.cast_nonneg g)
        linarith only [hl, h]
      · have hl : c * (g : ℝ) ≤ (δ / 4) * (g : ℝ) :=
          mul_le_mul_of_nonneg_right ((min_le_right _ _).trans (min_le_right _ _)) (Nat.cast_nonneg g)
        linarith only [hl, h]
    calc
      _ = (c * (g : ℝ)) * (g : ℝ) := by ring
      _ ≤ (k : ℝ) * (g : ℝ) := mul_le_mul_of_nonneg_right hb (Nat.cast_nonneg g)
      _ ≤ _ := mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (Nat.cast_nonneg e)) (Nat.cast_nonneg k)

namespace XorSignalCircuit

variable {I O V J T : Type} [Fintype I] [Fintype O] [Fintype V] [Fintype J] [Fintype T]
    [DecidableEq I] [DecidableEq O] [DecidableEq V] [DecidableEq J] [DecidableEq T]
    (C : XorSignalCircuit I O V)

theorem rigidity_edit_budget_treeDecomposition
    (W : Bits J →ₗ[Bit] Bits I) (D : GraphTreeDecomposition C.signalGraph T)
    (J₀ E : Bits I →ₗ[Bit] Bits O) (d s v L w j μ : ℕ)
    (hL : 0 < L) (hv : v ≤ L) (hw : ∀ t, (D.bag t).card ≤ w + 1)
    (hJ : Module.finrank Bit J₀.range ≤ j)
    (hload : ∀ k, HammingWeight (W (Pi.single k 1)) ≤ v)
    (hμ : ∀ i, (Finset.univ.filter fun k => W (Pi.single k 1) i ≠ 0).card ≤ μ)
    (hd : ∀ z : Bits J, z ≠ 0 → d ≤ HammingWeight z + HammingWeight ((C.outputMap + J₀ + E) (W z))) :
    ∃ b : ℕ,
      (s + 1) * b ≤ (w + 1) * Fintype.card O ∧
      ((Fintype.card J ⌈/⌉ L.choose v) / (b + j + 1)) *
        (d - v * (Fintype.card O / L + s) - (b + j) - 1) ≤ μ * (editedEntries E).card := by
  obtain ⟨removed, assign, hsize, hedge, hweight⟩ := C.exists_decomposition_output_separator D s w hw
  obtain ⟨chosen, loads, hsep, hloadCount, hout, hcap⟩ :=
    C.exists_sparseLoadCut W removed assign hedge s v L hL hv hweight hload
  let input := C.cutInputs chosen removed
  let output := C.cutOutputs chosen
  have hcut : cutRank (C.outputMap + J₀) input output ≤ removed.card + j := by
    exact (cutRank_add_le C.outputMap J₀ input output).trans
      (Nat.add_le_add (C.cutRank_le_removed chosen removed hsep) ((cutRank_le_finrank J₀ input output).trans hJ))
  have hb := rigidity_edit_budget (C.outputMap + J₀) E W input output loads (removed.card + j) d μ hcap hcut hμ hd
  refine ⟨removed.card, hsize, ?_⟩
  exact (Nat.mul_le_mul (Nat.div_le_div_right hloadCount) (by change output.card ≤ _ at hout; omega)).trans hb

/-- The treewidth, low-rank term, and entry-edit count satisfy a
quadratic product bound once the chosen cut has the stated linear
load and output scales. -/
theorem rigidity_treewidth_product_bound
    (W : Bits J →ₗ[Bit] Bits I) (D : GraphTreeDecomposition C.signalGraph T)
    (J₀ E : Bits I →ₗ[Bit] Bits O) (g d s v L w j μ : ℕ)
    (a δ c B : ℝ) (hg : 0 < g) (ha : 0 < a) (hδ : 0 < δ) (hc : 0 < c) (hB : 0 < B)
    (hL : 0 < L) (hv : v ≤ L) (hw : ∀ t, (D.bag t).card ≤ w + 1)
    (hJ : Module.finrank Bit J₀.range ≤ j)
    (hload : ∀ k, HammingWeight (W (Pi.single k 1)) ≤ v)
    (hμ : ∀ i, (Finset.univ.filter fun k => W (Pi.single k 1) i ≠ 0).card ≤ μ)
    (hd : ∀ z : Bits J, z ≠ 0 → d ≤ HammingWeight z + HammingWeight ((C.outputMap + J₀ + E) (W z)))
    (hm : a * g ≤ ((Fintype.card J ⌈/⌉ L.choose v : ℕ) : ℝ))
    (hdg : δ * g ≤ d) (hout : ((v * (Fintype.card O / L + s) : ℕ) : ℝ) ≤ δ * g / 2)
    (hs : c * g ≤ (s : ℝ) + 1) (hn : (Fintype.card O : ℝ) ≤ B * g) :
    (min (a * δ / (8 * ((μ : ℝ) + 1))) (min (a / 2) (δ / 4)) / (B / c + 1)) * (g : ℝ) ^ 2 ≤
      ((w : ℝ) + j + 1) * ((g : ℝ) + (editedEntries E).card) := by
  obtain ⟨b, hcount, hbudget⟩ := C.rigidity_edit_budget_treeDecomposition W D J₀ E d s v L w j μ
    hL hv hw hJ hload hμ hd
  have hg' : 0 < (g : ℝ) := by exact_mod_cast hg
  have hsize : ((s : ℝ) + 1) * (b : ℝ) ≤ ((w : ℝ) + 1) * (Fintype.card O : ℝ) := by exact_mod_cast hcount
  have hbG : (c * (b : ℝ)) * (g : ℝ) ≤ (((w : ℝ) + 1) * B) * (g : ℝ) := calc
    _ = (c * g) * b := by ring
    _ ≤ ((s : ℝ) + 1) * b := mul_le_mul_of_nonneg_right hs (by positivity)
    _ ≤ ((w : ℝ) + 1) * (Fintype.card O : ℝ) := hsize
    _ ≤ ((w : ℝ) + 1) * (B * g) := mul_le_mul_of_nonneg_left hn (by positivity)
    _ = _ := by ring
  have hb : (b : ℝ) ≤ (B / c) * ((w : ℝ) + 1) := by
    rw [div_mul_eq_mul_div]
    apply (le_div_iff₀ hc).mpr
    convert le_of_mul_le_mul_right hbG hg' using 1 <;> ring
  have hwidth : ((b : ℝ) + j + 1) ≤ (B / c + 1) * ((w : ℝ) + j + 1) := by
    have hj : 0 ≤ (B / c) * (j : ℝ) := by positivity
    have hw' : 0 ≤ (w : ℝ) := by positivity
    nlinarith only [hb, hj, hw']
  have h := rigidity_product_of_edit_budget g (Fintype.card J ⌈/⌉ L.choose v) (v * (Fintype.card O / L + s))
    (b + j) d (editedEntries E).card μ a δ ha hδ hm hdg hout hbudget
  rw [div_mul_eq_mul_div]
  apply (div_le_iff₀ (by positivity)).mpr
  calc
    _ ≤ ((b : ℝ) + j + 1) * ((g : ℝ) + (editedEntries E).card) := by simpa only [Nat.cast_add] using h
    _ ≤ ((B / c + 1) * ((w : ℝ) + j + 1)) * ((g : ℝ) + (editedEntries E).card) :=
      mul_le_mul_of_nonneg_right hwidth (by positivity)
    _ = _ := by ring

/-- A fixed bin size from `exists_treewidth_bin_size` yields a
positive quadratic tradeoff constant at linear load count and
systematic distance and bounded load weight and incidence. -/
theorem rigidity_treewidth_of_linear_scales
    (W : Bits J →ₗ[Bit] Bits I) (D : GraphTreeDecomposition C.signalGraph T)
    (J₀ E : Bits I →ₗ[Bit] Bits O) (g d v vMax L w j μ : ℕ) (B δ qMin : ℝ)
    (hg : 0 < g) (hB : 0 < B) (hδ : 0 < δ) (hqMin : 0 < qMin)
    (hL : 0 < L) (hv : v ≤ vMax) (hvL : vMax ≤ L) (hbin : B * vMax / (L : ℝ) ≤ δ / 4)
    (hw : ∀ t, (D.bag t).card ≤ w + 1) (hJ : Module.finrank Bit J₀.range ≤ j)
    (hload : ∀ k, HammingWeight (W (Pi.single k 1)) ≤ v)
    (hμ : ∀ i, (Finset.univ.filter fun k => W (Pi.single k 1) i ≠ 0).card ≤ μ)
    (hd : ∀ z : Bits J, z ≠ 0 → d ≤ HammingWeight z + HammingWeight ((C.outputMap + J₀ + E) (W z)))
    (hm : qMin * g ≤ Fintype.card J) (hdg : δ * g ≤ d) (hn : (Fintype.card O : ℝ) ≤ B * g) :
    let c := δ / (4 * ((vMax : ℝ) + 1))
    let a := qMin / (2 : ℝ) ^ L
    let constant := min (a * δ / (8 * ((μ : ℝ) + 1))) (min (a / 2) (δ / 4)) / (B / c + 1)
    0 < constant ∧ constant * (g : ℝ) ^ 2 ≤ ((w : ℝ) + j + 1) * ((g : ℝ) + (editedEntries E).card) := by
  let c := δ / (4 * ((vMax : ℝ) + 1))
  let s := ⌊c * g⌋₊
  let a := qMin / (2 : ℝ) ^ L
  have hc : 0 < c := by dsimp [c]; positivity
  have ha : 0 < a := by dsimp [a]; positivity
  obtain ⟨hcount, hout, hs⟩ := sparse_cut_scale_bounds g (Fintype.card O) (Fintype.card J) v vMax L
    B δ qMin hδ hn hm hL hv hvL hbin
  exact ⟨by positivity, C.rigidity_treewidth_product_bound W D J₀ E g d s v L w j μ a δ c B hg ha hδ hc hB
    hL (hv.trans hvL) hw hJ hload hμ hd hcount hdg hout hs hn⟩

end XorSignalCircuit

end

end QLDPCEncoding
