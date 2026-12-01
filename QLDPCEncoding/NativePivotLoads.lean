import QLDPCEncoding.SystematicLine
import QLDPCEncoding.SparseLayerWeights

/-!
# Free loads on the actual native pivot
-/

namespace QLDPCEncoding

open QEC.Coding
open scoped Matrix

noncomputable section

/-- Whether a native matrix acts along the left or right physical line. -/
inductive PivotSide
  | left
  | right

namespace PivotSide

variable {A B C G : Type} [Group G] [Fintype G] [Fintype A] [Fintype B]

def linear (side : PivotSide) (M : Matrix B A (MonoidAlgebra Bit G)) : Line A G →ₗ[Bit] Line B G :=
  match side with
  | .left => regularLine M
  | .right => rightRegularLine M

def invertible [DecidableEq A] (side : PivotSide) (M : (Matrix A A (MonoidAlgebra Bit G))ˣ) :
    Line A G ≃ₗ[Bit] Line A G :=
  match side with
  | .left => regularLineUnit M
  | .right => rightRegularLineUnit M

theorem linear_mul (side : PivotSide) (M : Matrix C B (MonoidAlgebra Bit G))
    (N : Matrix B A (MonoidAlgebra Bit G)) :
    side.linear (M * N) = (side.linear M).comp (side.linear N) := by
  cases side
  · exact regularLine_mul M N
  · exact rightRegularLine_mul M N

theorem invertible_symm_apply [DecidableEq A] (side : PivotSide) (M : (Matrix A A (MonoidAlgebra Bit G))ˣ)
    (x : Line A G) : (side.invertible M).symm x = side.linear (M⁻¹).val x := by
  cases side <;> rfl

theorem column_row_weights [DecidableEq A] [DecidableEq B] [DecidableEq G]
    (side : PivotSide) (M : Matrix B A (MonoidAlgebra Bit G)) :
    (∀ i, HammingWeight (side.linear M (Pi.single i 1)) ≤ (translationTerms M).length) ∧
      ∀ j, (Finset.univ.filter fun i => side.linear M (Pi.single i 1) j ≠ 0).card ≤ (translationTerms M).length := by
  cases side with
  | left =>
    have h : (translationLayers (translationTerms M)).linear = regularLine M := by
      rw [translationLayers_regularLine, sum_translationTerms_matrix]
    constructor
    · intro i
      simpa only [linear, ← h, ← translationLayers_length] using
        (translationLayers (translationTerms M)).column_weight_le_length i
    · intro j
      simpa only [HammingWeight, hammingSupport, linear, ← h, ← translationLayers_length] using
        (translationLayers (translationTerms M)).row_weight_le_length j
  | right =>
    have h : (rightTranslationLayers (translationTerms M)).linear = rightRegularLine M := by
      rw [rightTranslationLayers_regularLine, sum_translationTerms_matrix]
    constructor
    · intro i
      simpa only [linear, ← h, ← rightTranslationLayers_length] using
        (rightTranslationLayers (translationTerms M)).column_weight_le_length i
    · intro j
      simpa only [HammingWeight, hammingSupport, linear, ← h, ← rightTranslationLayers_length] using
        (rightTranslationLayers (translationTerms M)).row_weight_le_length j

end PivotSide

namespace SystematicNativePivot

variable {A J G : Type} [Group G] [Fintype G] [Fintype A] [Fintype J]
  [DecidableEq A] [DecidableEq J]
variable {L : PairedLabels A G} {H : Matrix J A Bit} (P : SystematicNativePivot L H)

/-- The free labels omit both pivot sets. -/
def lineFreeLabels : Finset A := Finset.univ \ (P.pivotLabels false ∪ P.pivotLabels true)

theorem card_lineFreeLabels : Fintype.card P.lineFreeLabels = Fintype.card A - 2 * Fintype.card J := by
  rw [Fintype.card_coe, lineFreeLabels, Finset.card_sdiff_of_subset (Finset.subset_univ _),
    Finset.card_union_of_disjoint P.pivotLabels_disjoint]
  simp only [Finset.card_univ, card_pivotLabels, two_mul]

theorem lineFreeLabels_subset_input : P.lineFreeLabels ⊆ P.inputLabels := by
  intro a ha
  have h : a ∉ P.pivotLabels false ∪ P.pivotLabels true := (Finset.mem_sdiff.mp ha).2
  change a ∈ Finset.univ \ P.pivotLabels true
  exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hp => h (Finset.mem_union_right _ hp)⟩

theorem pivot_not_mem_lineFreeLabels (i : Bool) (a : P.pivotLabels i) : a.val ∉ P.lineFreeLabels := by
  intro h
  apply (Finset.mem_sdiff.mp h).2
  cases i
  · exact Finset.mem_union_left _ a.property
  · exact Finset.mem_union_right _ a.property

def lineFreeEmbedding : P.lineFreeLabels ↪ P.inputLabels :=
  ⟨fun a => ⟨a.val, P.lineFreeLabels_subset_input a.property⟩,
    fun _ _ h => Subtype.ext (congrArg (fun i : P.inputLabels => i.val) h)⟩

/-- Only the free columns of the systematic load enter the inverse lower bound. -/
def freeLoadBlock : Matrix J P.lineFreeLabels (MonoidAlgebra Bit G) :=
  P.loadBlock.submatrix id P.lineFreeEmbedding

def freeLoadMap (side : PivotSide) : Line P.lineFreeLabels G →ₗ[Bit] Line J G :=
  side.linear P.freeLoadBlock

def pivotMap (side : PivotSide) : Line J G ≃ₗ[Bit] Line J G :=
  side.invertible P.pivot

def padFreeInput : Line P.lineFreeLabels G →ₗ[Bit] Line P.inputLabels G :=
  (selectLine P.inputLabels).comp (padLine P.lineFreeLabels)

private theorem linear_padFreeInput (side : PivotSide) (x : Line P.lineFreeLabels G) :
    side.linear (pivotProjection (G := G) P.lineFreeEmbedding).transpose x = P.padFreeInput x := by
  funext ⟨a, g⟩
  by_cases ha : a.val ∈ P.lineFreeLabels
  · let b : P.lineFreeLabels := ⟨a.val, ha⟩
    have hab : P.lineFreeEmbedding b = a := Subtype.ext rfl
    have he : P.padFreeInput x (a, g) = x (b, g) := dif_pos ha
    rw [he, ← hab]
    cases side
    · exact regularLine_pivotPadding_on P.lineFreeEmbedding x b g
    · exact rightRegularLine_pivotPadding_on P.lineFreeEmbedding x b g
  · have hf : a ∉ Set.range P.lineFreeEmbedding := fun ⟨b, hb⟩ => ha ((congrArg Subtype.val hb) ▸ b.property)
    rw [show P.padFreeInput x (a, g) = 0 from dif_neg ha]
    cases side
    · exact regularLine_pivotPadding_off P.lineFreeEmbedding x a g hf
    · exact rightRegularLine_pivotPadding_off P.lineFreeEmbedding x a g hf

theorem loadBlock_padFreeInput (side : PivotSide) (x : Line P.lineFreeLabels G) :
    side.linear P.loadBlock (P.padFreeInput x) = P.freeLoadMap side x := by
  rw [← P.linear_padFreeInput side, ← LinearMap.comp_apply, ← PivotSide.linear_mul,
    mul_pivotProjection_transpose]
  rfl

theorem hammingWeight_padFreeInput (x : Line P.lineFreeLabels G) :
    HammingWeight (P.padFreeInput x) = HammingWeight x := by
  let e := P.lineFreeEmbedding.prodMap (Function.Embedding.refl G)
  have hs : hammingSupport (P.padFreeInput x) = (hammingSupport x).map e := by
    ext ⟨a, g⟩
    simp only [hammingSupport, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
    constructor
    · intro h
      by_cases ha : a.val ∈ P.lineFreeLabels
      · let b : P.lineFreeLabels := ⟨a.val, ha⟩
        exact ⟨(b, g), fun hb => h ((dif_pos ha).trans hb), Prod.ext (Subtype.ext rfl) rfl⟩
      · exact (h (dif_neg ha)).elim
    · rintro ⟨⟨b, h⟩, hb, he⟩
      have ha : P.lineFreeEmbedding b = a := congrArg Prod.fst he
      have hg : h = g := congrArg Prod.snd he
      subst a
      subst g
      exact fun hz => hb ((dif_pos b.property).symm.trans hz)
  simp only [HammingWeight, hs, Finset.card_map]

variable [DecidableEq G]

theorem freeLoad_terms_le :
    (translationTerms P.freeLoadBlock).length ≤ Fintype.card J * Fintype.card P.lineFreeLabels * Fintype.card A := by
  let C : Matrix A P.lineFreeLabels Bit := P.localChange.val.submatrix id Subtype.val
  have h : P.freeLoadBlock = normalizedShiftedBlock L H C := rfl
  have hOne : (1 : Matrix J J Bit).map (algebraMap Bit (MonoidAlgebra Bit G)) = 1 :=
    Matrix.map_one (algebraMap Bit (MonoidAlgebra Bit G))
    (map_zero (algebraMap Bit (MonoidAlgebra Bit G))) (map_one (algebraMap Bit (MonoidAlgebra Bit G)))
  have hBound := normalizedShiftedBlock_terms_le L H C (1 : Matrix J J Bit)
  rw [hOne, Matrix.one_mul, ← h] at hBound
  exact hBound

/-- Both input fan-out and output fan-in of the native load are bounded
by local parameters, for either physical orientation. -/
theorem freeLoad_column_row_weights (side : PivotSide) :
    let v := Fintype.card J * Fintype.card P.lineFreeLabels * Fintype.card A
    (∀ i, HammingWeight (P.freeLoadMap side (Pi.single i 1)) ≤ v) ∧
      ∀ j, (Finset.univ.filter fun i => P.freeLoadMap side (Pi.single i 1) j ≠ 0).card ≤ v := by
  obtain ⟨hCol, hRow⟩ := side.column_row_weights P.freeLoadBlock
  exact ⟨fun i => (hCol i).trans P.freeLoad_terms_le, fun j => (hRow j).trans P.freeLoad_terms_le⟩

end SystematicNativePivot

end

end QLDPCEncoding
