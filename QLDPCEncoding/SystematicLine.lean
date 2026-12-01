import QLDPCEncoding.IdentifiedEndpoints
import QLDPCEncoding.SystematicNativePivot
import QLDPCEncoding.RegularLineProjection

/-!
# The systematic line change

The local matrix is followed algebraically on its input side by the
inverse shear. Their product sends the two native endpoints onto the
selected disjoint pivots. The shifted pivot retains its original invertible
matrix, as required by the circuit construction.
-/

namespace QLDPCEncoding

noncomputable section

open scoped Matrix

-- Use the ordinary rectangular product before elaborating the dimensions.
local notation:70 M " *ₘ " N =>
  @HMul.hMul _ _ _ Matrix.instHMulOfFintypeOfMulOfAddCommMonoid M N

variable {A G J : Type} [Group G] [Fintype G] [Fintype A] [Fintype J]
  [DecidableEq A] [DecidableEq J]

/-- A single row block of the native stack, expressed in the left regular algebra. -/
def endpointBlock (L : PairedLabels A G) (H : Matrix J A Bit) (i : Bool) :
    Matrix J A (MonoidAlgebra Bit G) :=
  (leftGroupStack L H).submatrix (fun j => (i, j)) id

theorem regularLine_endpointBlock_apply (L : PairedLabels A G) (H : Matrix J A Bit)
    (i : Bool) (x : Line A G) (j : J) (g : G) :
    regularLine (endpointBlock L H i) x (j, g) = L.leftEndpoint H i x (j, g) :=
  regularLine_leftGroupStack_apply L H x i j g

namespace SystematicNativePivot

variable {L : PairedLabels A G} {H : Matrix J A Bit} (P : SystematicNativePivot L H)

def inputEmbedding : (↥P.inputLabels) ↪ A := ⟨Subtype.val, Subtype.val_injective⟩

theorem input_off_pivot (a : ↥P.inputLabels) : a.val ∉ Set.range P.second := by
  rintro ⟨j, hj⟩
  exact (Finset.mem_sdiff.mp a.prop).2 (Finset.mem_map.mpr ⟨j, Finset.mem_univ _, hj⟩)

theorem mem_inputLabels_iff (a : A) : a ∈ P.inputLabels ↔ a ∉ Set.range P.second := by
  constructor
  · intro ha
    exact P.input_off_pivot ⟨a, ha⟩
  · intro ha
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun h => by
      obtain ⟨j, _, hj⟩ := Finset.mem_map.mp h
      exact ha ⟨j, hj⟩⟩

/-- Read a physical line as the input of the shear and its second pivots. -/
def splitLabels : (↥P.inputLabels) ⊕ J ≃ A :=
  Equiv.ofBijective (Sum.elim Subtype.val P.second) (by
    constructor
    · rintro (a | j) (b | k) h
      · exact congrArg Sum.inl (Subtype.ext h)
      · exact (P.input_off_pivot a ⟨k, h.symm⟩).elim
      · exact (P.input_off_pivot b ⟨j, h⟩).elim
      · exact congrArg Sum.inr (P.second.injective h)
    · intro a
      by_cases h : a ∈ Set.range P.second
      · obtain ⟨j, rfl⟩ := h
        exact ⟨Sum.inr j, rfl⟩
      · exact ⟨Sum.inl ⟨a, (P.mem_inputLabels_iff a).mpr h⟩, rfl⟩)

def splitWires : (↥P.inputLabels × G) ⊕ (J × G) ≃ A × G :=
  (Equiv.sumProdDistrib (↥P.inputLabels) J G).symm.trans
    (P.splitLabels.prodCongr (Equiv.refl G))

@[simp] theorem splitWires_input (a : ↥P.inputLabels) (g : G) :
    P.splitWires (.inl (a, g)) = (a.val, g) := rfl

@[simp] theorem splitWires_pivot (j : J) (g : G) :
    P.splitWires (.inr (j, g)) = (P.second j, g) := rfl

def pivotEmbedding (i : Bool) : J ↪ A := if i then P.second else P.first

def pivotLabels (i : Bool) : Finset A := Finset.univ.map (P.pivotEmbedding i)

def pivotLabelEquiv (i : Bool) : J ≃ P.pivotLabels i :=
  Equiv.ofBijective (fun j => ⟨P.pivotEmbedding i j, Finset.mem_map.mpr ⟨j, Finset.mem_univ _, rfl⟩⟩)
    ⟨fun _ _ h => (P.pivotEmbedding i).injective (congrArg Subtype.val h), fun a => by
      obtain ⟨j, _, hj⟩ := Finset.mem_map.mp a.prop
      exact ⟨j, Subtype.ext hj⟩⟩

theorem pivotLabels_disjoint : Disjoint (P.pivotLabels false) (P.pivotLabels true) := by
  apply Finset.disjoint_left.mpr
  intro a h₀ h₁
  obtain ⟨i, _, hi⟩ := Finset.mem_map.mp h₀
  obtain ⟨j, _, hj⟩ := Finset.mem_map.mp h₁
  exact P.disjoint j ⟨i, hi.trans hj.symm⟩

@[simp] theorem card_pivotLabels (i : Bool) : (P.pivotLabels i).card = Fintype.card J := by
  simp [pivotLabels]

def localUnit : (Matrix A A (MonoidAlgebra Bit G))ˣ := liftBinaryUnit P.localChange

/-- The load added to the second pivots after solving the shifted minor. -/
def inverseLoad : Matrix J (↥P.inputLabels) (MonoidAlgebra Bit G) := (P.pivot⁻¹).val *ₘ P.loadBlock

private def embeddedLoad : Matrix A A (MonoidAlgebra Bit G) :=
  ((pivotProjection (G := G) P.second).transpose *ₘ P.inverseLoad) *ₘ
    pivotProjection (G := G) P.inputEmbedding

private theorem embeddedLoad_square : P.embeddedLoad * P.embeddedLoad = 0 := by
  let S := pivotProjection (G := G) P.second
  let F := pivotProjection (G := G) P.inputEmbedding
  have hz : F * S.transpose = 0 :=
    pivotProjections_mul_transpose_of_disjoint P.inputEmbedding P.second
      (fun a j h => P.input_off_pivot a ⟨j, h.symm⟩)
  change (S.transpose * P.inverseLoad * F) * (S.transpose * P.inverseLoad * F) = 0
  calc
    _ = (S.transpose * P.inverseLoad) * (F * S.transpose) * (P.inverseLoad * F) := by
      simp only [Matrix.mul_assoc]
    _ = _ := by rw [hz, Matrix.mul_zero, Matrix.zero_mul]

/-- The systematic shear is its own inverse in characteristic two. -/
def shearUnit : (Matrix A A (MonoidAlgebra Bit G))ˣ := by
  let S := 1 + P.embeddedLoad
  have hs : S * S = 1 := by
    dsimp only [S]
    rw [Matrix.add_mul, Matrix.one_mul, Matrix.mul_add, Matrix.mul_one,
      P.embeddedLoad_square, add_zero, add_assoc, binary_add_self, add_zero]
  exact ⟨S, S, hs, hs⟩

@[simp] theorem shearUnit_inv : P.shearUnit⁻¹ = P.shearUnit := by
  apply Units.ext
  rfl

def lineChangeUnit : (Matrix A A (MonoidAlgebra Bit G))ˣ := P.localUnit * P.shearUnit

private theorem first_local : endpointBlock L H false * P.localUnit.val = pivotProjection P.first := by
  have h : endpointBlock L H false = H.map (algebraMap Bit (MonoidAlgebra Bit G)) := by
    apply Matrix.ext
    intro j a
    rfl
  rw [h, show P.localUnit.val = P.localChange.val.map (algebraMap Bit (MonoidAlgebra Bit G)) from rfl,
    ← Matrix.map_mul]
  apply Matrix.ext
  intro j a
  change algebraMap Bit (MonoidAlgebra Bit G) ((H * P.localChange.val) j a) =
    if P.first j = a then 1 else 0
  rw [P.first_eq]
  split
  · exact map_one (algebraMap Bit (MonoidAlgebra Bit G))
  · exact map_zero (algebraMap Bit (MonoidAlgebra Bit G))

theorem first_lineChange :
    endpointBlock L H false * P.lineChangeUnit.val = pivotProjection P.first := by
  rw [lineChangeUnit, Units.val_mul, ← Matrix.mul_assoc, P.first_local]
  change pivotProjection P.first * (1 + P.embeddedLoad) = pivotProjection P.first
  rw [Matrix.mul_add, Matrix.mul_one]
  have hz : pivotProjection (G := G) P.first * (pivotProjection (G := G) P.second).transpose = 0 :=
    pivotProjections_mul_transpose_of_disjoint P.first P.second (fun i j h => P.disjoint j ⟨i, h⟩)
  have he : pivotProjection (G := G) P.first * P.embeddedLoad = 0 := by
    unfold embeddedLoad
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hz, Matrix.zero_mul, Matrix.zero_mul]
  rw [he, add_zero]

theorem second_lineChange :
    endpointBlock L H true * P.lineChangeUnit.val = P.pivot.val *ₘ pivotProjection (G := G) P.second := by
  let E := endpointBlock L H true * P.localUnit.val
  let B := pivotProjection (G := G) P.second
  let F := pivotProjection (G := G) P.inputEmbedding
  have hM : E * B.transpose = P.pivot.val := by
    rw [mul_pivotProjection_transpose, P.pivot_eq]
    rfl
  have hW : E * F.transpose = P.loadBlock := by
    rw [mul_pivotProjection_transpose]
    rfl
  have hsum : B.transpose * B + F.transpose * F = 1 :=
    pivotProjection_partition P.second P.inputEmbedding
      (fun j a h => P.input_off_pivot a ⟨j, h⟩) (fun a => by
        by_cases h : a ∈ Set.range P.second
        · exact Or.inl h
        · exact Or.inr ⟨⟨a, (P.mem_inputLabels_iff a).mpr h⟩, rfl⟩)
  have hsplit : E = P.pivot.val * B + P.loadBlock * F := by
    calc
      E = E * (B.transpose * B + F.transpose * F) := by rw [hsum, Matrix.mul_one]
      _ = _ := by rw [Matrix.mul_add, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hM, hW]
  have hupdate : E * P.embeddedLoad = P.loadBlock * F := by
    change E * (B.transpose * ((P.pivot⁻¹).val * P.loadBlock) * F) = _
    calc
      _ = (E * B.transpose) * (P.pivot⁻¹).val * P.loadBlock * F := by
        simp only [Matrix.mul_assoc]
      _ = _ := by rw [hM, Units.mul_inv, Matrix.one_mul]
  rw [lineChangeUnit, Units.val_mul, ← Matrix.mul_assoc]
  change E * (1 + P.embeddedLoad) = P.pivot.val * B
  rw [Matrix.mul_add, Matrix.mul_one, hupdate, hsplit, add_assoc, binary_add_self, add_zero]

def leftChange : Line A G ≃ₗ[Bit] Line A G := regularLineUnit P.lineChangeUnit

def rightChange : Line A G ≃ₗ[Bit] Line A G := rightRegularLineUnit P.lineChangeUnit

/-- The inverse adder reads precisely the complementary labels and writes only
the second pivots in the physical left line. -/
theorem leftShear_split (x : Line A G) :
    regularLine P.shearUnit.val x ∘ P.splitWires =
      updatedLine (regularLine P.loadBlock) (regularLineUnit P.pivot) (x ∘ P.splitWires) := by
  have hinput : regularLine (pivotProjection (G := G) P.inputEmbedding) x =
      (x ∘ P.splitWires) ∘ Sum.inl := by
    funext ⟨a, g⟩
    exact regularLine_pivotProjection_apply P.inputEmbedding x a g
  have hmap : regularLine P.shearUnit.val = LinearMap.id +
      (regularLine (pivotProjection (G := G) P.second).transpose).comp
        ((regularLine (P.pivot⁻¹).val).comp ((regularLine P.loadBlock).comp
          (regularLine (pivotProjection P.inputEmbedding)))) := by
    change regularLine (1 + P.embeddedLoad) = _
    simp only [embeddedLoad, inverseLoad, regularLine_add, regularLine_one, regularLine_mul,
      LinearMap.comp_assoc]
  rw [hmap]
  funext w
  rcases w with ⟨a, g⟩ | ⟨j, g⟩
  · change x (a.val, g) + regularLine (pivotProjection P.second).transpose _ (a.val, g) = _
    rw [regularLine_pivotPadding_off P.second _ _ _ (P.input_off_pivot a), add_zero]
    rfl
  · change x (P.second j, g) + regularLine (pivotProjection P.second).transpose
        (regularLine (P.pivot⁻¹).val (regularLine P.loadBlock
          (regularLine (pivotProjection P.inputEmbedding) x))) (P.second j, g) = _
    rw [regularLine_pivotPadding_on, hinput]
    rfl

/-- The same physical split implements the right regular inverse adder. -/
theorem rightShear_split (x : Line A G) :
    rightRegularLine P.shearUnit.val x ∘ P.splitWires =
      updatedLine (rightRegularLine P.loadBlock) (rightRegularLineUnit P.pivot)
        (x ∘ P.splitWires) := by
  have hinput : rightRegularLine (pivotProjection (G := G) P.inputEmbedding) x =
      (x ∘ P.splitWires) ∘ Sum.inl := by
    funext ⟨a, g⟩
    exact rightRegularLine_pivotProjection_apply P.inputEmbedding x a g
  have hmap : rightRegularLine P.shearUnit.val = LinearMap.id +
      (rightRegularLine (pivotProjection (G := G) P.second).transpose).comp
        ((rightRegularLine (P.pivot⁻¹).val).comp ((rightRegularLine P.loadBlock).comp
          (rightRegularLine (pivotProjection P.inputEmbedding)))) := by
    change rightRegularLine (1 + P.embeddedLoad) = _
    rw [← rightRegularLineHom_apply, map_add, map_one]
    simp only [rightRegularLineHom_apply, embeddedLoad, inverseLoad, rightRegularLine_mul,
      LinearMap.comp_assoc]
    rfl
  rw [hmap]
  funext w
  rcases w with ⟨a, g⟩ | ⟨j, g⟩
  · change x (a.val, g) + rightRegularLine (pivotProjection P.second).transpose _ (a.val, g) = _
    rw [rightRegularLine_pivotPadding_off P.second _ _ _ (P.input_off_pivot a), add_zero]
    rfl
  · change x (P.second j, g) + rightRegularLine (pivotProjection P.second).transpose
        (rightRegularLine (P.pivot⁻¹).val (rightRegularLine P.loadBlock
          (rightRegularLine (pivotProjection P.inputEmbedding) x))) (P.second j, g) = _
    rw [rightRegularLine_pivotPadding_on, hinput]
    rfl

theorem leftChange_inv_factors : P.leftChange.symm.toLinearMap =
    (regularLine P.shearUnit.val).comp (atAddresses (P.localChange⁻¹).val.mulVecLin) := by
  change regularLine ((P.localUnit * P.shearUnit)⁻¹).val = _
  rw [mul_inv_rev, P.shearUnit_inv, Units.val_mul, regularLine_mul]
  congr 1
  exact regularLine_local _

theorem rightChange_factors : P.rightChange.toLinearMap =
    (atAddresses P.localChange.val.mulVecLin).comp (rightRegularLine P.shearUnit.val) := by
  change rightRegularLine (P.localUnit * P.shearUnit).val = _
  rw [Units.val_mul, rightRegularLine_mul]
  congr 1
  exact rightRegularLine_local _

def leftPivotChange (i : Bool) : Line (P.pivotLabels i) G ≃ₗ[Bit] Line J G :=
  (relabelLine (G := G) (P.pivotLabelEquiv i).symm).trans
    (if i then regularLineUnit P.pivot else LinearEquiv.refl Bit _)

def rightPivotChange (i : Bool) : Line (P.pivotLabels i) G ≃ₗ[Bit] Line J G :=
  (relabelLine (G := G) (P.pivotLabelEquiv i).symm).trans
    (if i then rightRegularLineUnit P.pivot else LinearEquiv.refl Bit _)

theorem leftEndpoint_after_change (i : Bool) :
    (L.leftEndpoint H i).comp P.leftChange.toLinearMap =
      (P.leftPivotChange i).toLinearMap.comp (selectLine (P.pivotLabels i)) := by
  apply LinearMap.ext
  intro x
  have he : relabelLine (P.pivotLabelEquiv i).symm (selectLine (P.pivotLabels i) x) =
      regularLine (pivotProjection (G := G) (P.pivotEmbedding i)) x := by
    funext ⟨j, g⟩
    rw [regularLine_pivotProjection_apply]
    rfl
  change L.leftEndpoint H i (regularLine P.lineChangeUnit.val x) = _
  have hE : L.leftEndpoint H i = regularLine (endpointBlock L H i) := by
    ext y ⟨j, g⟩
    exact (regularLine_endpointBlock_apply L H i y j g).symm
  rw [hE, ← LinearMap.comp_apply, ← regularLine_mul]
  change _ = (if i then regularLineUnit P.pivot else LinearEquiv.refl Bit _)
    (relabelLine (P.pivotLabelEquiv i).symm (selectLine (P.pivotLabels i) x))
  rw [he]
  cases i
  · rw [P.first_lineChange]
    rfl
  · rw [P.second_lineChange, regularLine_mul]
    rfl

theorem rightRegularEndpoint_after_change (i : Bool) :
    (rightRegularLine (endpointBlock L H i)).comp P.rightChange.toLinearMap =
      (P.rightPivotChange i).toLinearMap.comp (selectLine (P.pivotLabels i)) := by
  apply LinearMap.ext
  intro x
  have he : relabelLine (P.pivotLabelEquiv i).symm (selectLine (P.pivotLabels i) x) =
      rightRegularLine (pivotProjection (G := G) (P.pivotEmbedding i)) x := by
    funext ⟨j, g⟩
    rw [rightRegularLine_pivotProjection_apply]
    rfl
  change rightRegularLine (endpointBlock L H i) (rightRegularLine P.lineChangeUnit.val x) = _
  rw [← LinearMap.comp_apply, ← rightRegularLine_mul]
  change _ = (if i then rightRegularLineUnit P.pivot else LinearEquiv.refl Bit _)
    (relabelLine (P.pivotLabelEquiv i).symm (selectLine (P.pivotLabels i) x))
  rw [he]
  cases i
  · rw [P.first_lineChange]
    rfl
  · rw [P.second_lineChange, rightRegularLine_mul]
    rfl

end SystematicNativePivot

end

end QLDPCEncoding
