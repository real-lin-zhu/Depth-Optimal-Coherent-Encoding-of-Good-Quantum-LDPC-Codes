import QLDPCEncoding.Distance
import QLDPCEncoding.TannerLineWords
import QEC.Coding.QuantumTanner.TensorDuality

/-!
# Product expansion and the minimum-line distance estimate

The column, row and dual-tensor spaces are Lean-QECert's linear codes.
The product-expansion parameter here is the weight per active line,
`ρ * Δ` in the manuscript.
-/

namespace QLDPCEncoding.Tanner

open QEC.Coding QEC.Coding.QuantumTanner

noncomputable section

variable {A B : Type} [Fintype A] [Fintype B]

def activeColumns (c : Bits (A × B)) : ℕ := by
  classical
  exact (Finset.univ.filter fun b : B => columnRestriction b c ≠ 0).card

def activeRows (r : Bits (A × B)) : ℕ := by
  classical
  exact (Finset.univ.filter fun a : A => rowRestriction a r ≠ 0).card

/-- Every word of the row and column sum has a decomposition with the
stated Hamming weight per nonzero constituent line. -/
def HasProductExpansion (CA : LinearCode Bit A) (CB : LinearCode Bit B) (lineWeight : ℝ) : Prop :=
  ∀ y ∈ (dualTensorCode CA CB).carrier,
    ∃ c r : Bits (A × B), c ∈ (columnCode CA).carrier ∧ r ∈ (rowCode CB).carrier ∧ c + r = y ∧
      lineWeight * ((activeColumns c : ℝ) + activeRows r) ≤ HammingWeight y

private theorem zero_of_activeColumns_zero {c : Bits (A × B)} (h : activeColumns c = 0) : c = 0 := by
  classical
  funext ⟨a, b⟩
  have hcol : columnRestriction b c = 0 := by
    by_contra hn
    have hp : 0 < activeColumns c := Finset.card_pos.mpr ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_univ b, hn⟩⟩
    omega
  exact congrFun hcol a

private theorem zero_of_activeRows_zero {r : Bits (A × B)} (h : activeRows r = 0) : r = 0 := by
  classical
  funext ⟨a, b⟩
  have hrow : rowRestriction a r = 0 := by
    by_contra hn
    have hp : 0 < activeRows r := Finset.card_pos.mpr ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ a, hn⟩⟩
    omega
  exact congrFun hrow b

theorem HasProductExpansion.nonzero_weight {CA : LinearCode Bit A} {CB : LinearCode Bit B} {a : ℝ}
    (h : HasProductExpansion CA CB a) (ha : 0 ≤ a) {y : Bits (A × B)}
    (hy : y ∈ (dualTensorCode CA CB).carrier) (hy₀ : y ≠ 0) : a ≤ HammingWeight y := by
  obtain ⟨c, r, _, _, hsum, hweight⟩ := h y hy
  have hlines : 1 ≤ activeColumns c + activeRows r := by
    by_contra! hn
    have hc : activeColumns c = 0 := by omega
    have hr : activeRows r = 0 := by omega
    apply hy₀
    rw [← hsum, zero_of_activeColumns_zero hc, zero_of_activeRows_zero hr, zero_add]
  have hreal : 1 ≤ (activeColumns c : ℝ) + activeRows r := by exact_mod_cast hlines
  rw [← mul_one a]
  exact (mul_le_mul_of_nonneg_left hreal ha).trans hweight

theorem columnExtension_weight (b : B) (w : Bits A) :
    HammingWeight (columnExtension b w) = HammingWeight w := by
  classical
  let e : A ↪ A × B := ⟨fun a => (a, b), fun _ _ he => congrArg Prod.fst he⟩
  have he (a : A) : e a = (a, b) := rfl
  have hs : hammingSupport (columnExtension b w) = (hammingSupport w).map e := by
    ext ⟨a, b'⟩
    by_cases hb : b' = b
    · subst b'
      simp [hammingSupport, columnExtension, Finset.mem_map, he]
    · simp [hammingSupport, columnExtension, Finset.mem_map, he, hb, Ne.symm hb]
  simp only [HammingWeight, hs, Finset.card_map]

theorem rowExtension_weight (a : A) (w : Bits B) :
    HammingWeight (rowExtension a w) = HammingWeight w := by
  classical
  let e : B ↪ A × B := ⟨fun b => (a, b), fun _ _ he => congrArg Prod.snd he⟩
  have he (b : B) : e b = (a, b) := rfl
  have hs : hammingSupport (rowExtension a w) = (hammingSupport w).map e := by
    ext ⟨a', b⟩
    by_cases ha : a' = a
    · subst a'
      simp [hammingSupport, rowExtension, Finset.mem_map, he]
    · simp [hammingSupport, rowExtension, Finset.mem_map, he, ha, Ne.symm ha]
  simp only [HammingWeight, hs, Finset.card_map]

theorem columnExtension_mem_dualTensor {CA : LinearCode Bit A} {CB : LinearCode Bit B}
    (b : B) (w : Bits A) (hw : w ∈ CA.carrier) : columnExtension b w ∈ (dualTensorCode CA CB).carrier := by
  classical
  apply mem_dualTensorCode_of_column
  intro b'
  have he : columnRestriction b' (columnExtension b w) = if b' = b then w else 0 := by
    funext i
    by_cases hb : b' = b <;> simp [columnRestriction, columnExtension, hb]
  rw [he]
  split
  · exact hw
  · exact CA.carrier.zero_mem

theorem rowExtension_mem_dualTensor {CA : LinearCode Bit A} {CB : LinearCode Bit B}
    (i : A) (w : Bits B) (hw : w ∈ CB.carrier) : rowExtension i w ∈ (dualTensorCode CA CB).carrier := by
  classical
  apply mem_dualTensorCode_of_row
  intro i'
  have he : rowRestriction i' (rowExtension i w) = if i' = i then w else 0 := by
    funext b
    by_cases hi : i' = i <;> simp [rowRestriction, rowExtension, hi]
  rw [he]
  split
  · exact hw
  · exact CB.carrier.zero_mem

theorem HasProductExpansion.column_distance {CA : LinearCode Bit A} {CB : LinearCode Bit B} {a : ℝ}
    (h : HasProductExpansion CA CB a) (ha : 0 ≤ a) (b : B) (w : Bits A) (hw : w ∈ CA.carrier) (hn : w ≠ 0) :
    a ≤ HammingWeight w := by
  have hne : columnExtension b w ≠ 0 := fun hz => hn (by
    funext i
    simpa [columnExtension] using congrFun hz (i, b))
  simpa only [columnExtension_weight] using h.nonzero_weight ha (columnExtension_mem_dualTensor b w hw) hne

theorem HasProductExpansion.row_distance {CA : LinearCode Bit A} {CB : LinearCode Bit B} {a : ℝ}
    (h : HasProductExpansion CA CB a) (ha : 0 ≤ a) (i : A) (w : Bits B) (hw : w ∈ CB.carrier) (hn : w ≠ 0) :
    a ≤ HammingWeight w := by
  have hne : rowExtension i w ≠ 0 := fun hz => hn (by
    funext b
    simpa [rowExtension] using congrFun hz (i, b))
  simpa only [rowExtension_weight] using h.nonzero_weight ha (rowExtension_mem_dualTensor i w hw) hne

namespace LineWords

variable {G : Type} [Group G] [Fintype G] [DecidableEq G] [DecidableEq A] [DecidableEq B]
  (h : LineWords A B G) (L : PairedLabels A G) (R : PairedLabels B G)

def RespectsCodes (CA : LinearCode Bit A) (CB : LinearCode Bit B) : Prop :=
  (∀ e, h.left e ∈ CB.carrier) ∧ ∀ e, h.right e ∈ CA.carrier

/-- No row/column decomposition of a vertex word uses fewer active lines. -/
def LocallyLineMinimal (CA : LinearCode Bit A) (CB : LinearCode Bit B) : Prop :=
  ∀ v (c r : Bits (A × B)), c ∈ (columnCode CA).carrier → r ∈ (rowCode CB).carrier →
    c + r = h.cornerWord L R v → activeDegree L R h.activeEdges v ≤ (activeColumns c : ℝ) + activeRows r

theorem cornerWord_mem_rowColumnSum {CA : LinearCode Bit A} {CB : LinearCode Bit B}
    (hc : h.RespectsCodes CA CB) (v : Vertex G) : h.cornerWord L R v ∈ (dualTensorCode CA CB).carrier := by
  refine Submodule.mem_sup.mpr ⟨(fun p => h.right (rightAt R v p.2) p.1), fun b => hc.2 (rightAt R v b),
    (fun p => h.left (leftAt L v p.1) p.2), fun a => hc.1 (leftAt L v a), ?_⟩
  funext p
  exact add_comm _ _

theorem cornerWeight_ge {CA : LinearCode Bit A} {CB : LinearCode Bit B} {a : ℝ}
    (hc : h.RespectsCodes CA CB) (hm : h.LocallyLineMinimal L R CA CB)
    (he : HasProductExpansion CA CB a) (ha : 0 ≤ a) (v : Vertex G) :
    a * activeDegree L R h.activeEdges v ≤ HammingWeight (h.cornerWord L R v) := by
  obtain ⟨c, r, hcol, hrow, hsum, hweight⟩ := he _ (h.cornerWord_mem_rowColumnSum L R hc v)
  exact (mul_le_mul_of_nonneg_left (hm v c r hcol hrow hsum) ha).trans hweight

variable [Nonempty A] [Nonempty B]

theorem activeEdgeWeight_ge {CA : LinearCode Bit A} {CB : LinearCode Bit B} {a : ℝ}
    (hc : h.RespectsCodes CA CB) (he : HasProductExpansion CA CB a) (ha : 0 ≤ a) (e : ↥h.activeEdges) :
    a ≤ h.edgeWeight e.val := by
  obtain ⟨e, he'⟩ := e
  have hne := (h.mem_activeEdges e).mp he'
  rcases e with e | e
  · exact he.row_distance ha (Classical.choice inferInstance) (h.left e) (hc.1 e) hne
  · exact he.column_distance ha (Classical.choice inferInstance) (h.right e) (hc.2 e) hne

/-- A parity-consistent, locally minimal line assignment supplies the
charge-free incidence inequality for the distance argument. -/
theorem locallyMinimal_incidence {CA : LinearCode Bit A} {CB : LinearCode Bit B} {ρ lam : ℝ}
    (hc : h.RespectsCodes CA CB) (hm : h.LocallyLineMinimal L R CA CB)
    (he : HasProductExpansion CA CB (ρ * Fintype.card A))
    (hpar : ∀ p, h.faceParity L R p = 0) (hΔ : Fintype.card B = Fintype.card A) (hρ : 0 < ρ) (hlam : 0 ≤ lam)
    (hL : WalkNormBound (leftSteps L) lam) (hR : WalkNormBound (rightSteps R) lam) :
    spectralMargin ρ lam * h.activeEdges.card ≤
      quadraticCoefficient ρ (Fintype.card A) * (h.activeEdges.card : ℝ) ^ 2 / Fintype.card G := by
  have hpos : 0 ≤ ρ * (Fintype.card A : ℝ) := mul_nonneg hρ.le (by positivity)
  have hedge (e : ↥h.activeEdges) : ρ * Fintype.card A ≤ parallelCount L R h.activeEdges e.val +
      (∑ i : Bool, activeDegree L R h.activeEdges (edgeEnd L R i e.val)) + 0 := by
    rw [add_zero]
    exact (h.activeEdgeWeight_ge hc he hpos e).trans (h.edgeWeight_le_parallel_and_endpoints L R hpar e.val)
  have hvertex (v : Vertex G) : ρ * Fintype.card A * activeDegree L R h.activeEdges v ≤
      oppositeCount L R h.activeEdges v + 0 := by
    rw [add_zero]
    exact (h.cornerWeight_ge L R hc hm he hpos v).trans (h.cornerWeight_le_oppositeCount L R hpar v)
  simpa using incidence_on_faces L R h.activeEdges hΔ hρ hlam hL hR (fun _ => 0) (fun _ => 0) hedge hvertex

/-- Connect the finite minimum-line count to the semantic CSS distance bound. -/
def minimumLineWitness {CA : LinearCode Bit A} {CB : LinearCode Bit B} {ρ lam : ℝ} (d : ℕ)
    (hc : h.RespectsCodes CA CB) (hm : h.LocallyLineMinimal L R CA CB)
    (he : HasProductExpansion CA CB (ρ * Fintype.card A))
    (hpar : ∀ p, h.faceParity L R p = 0) (hΔ : Fintype.card B = Fintype.card A) (hρ : 0 < ρ) (hlam : 0 ≤ lam)
    (hL : WalkNormBound (leftSteps L) lam) (hR : WalkNormBound (rightSteps R) lam)
    (hactive : h.activeEdges.Nonempty) (hcount : (h.activeEdges.card : ℝ) ≤ 2 * d / (ρ * Fintype.card A)) :
    MinimumLineWitness ρ (Fintype.card A) lam (Fintype.card G) d where
  active := h.activeEdges.card
  active_pos := by exact_mod_cast Finset.card_pos.mpr hactive
  active_le := hcount
  incidence := h.locallyMinimal_incidence L R hc hm he hpar hΔ hρ hlam hL hR

end LineWords

end

end QLDPCEncoding.Tanner
