import QLDPCEncoding.IdentifiedEndpoints

/-!
# Line completions and physical logical slices

Line words are determined by their free coordinates. Row and column
placements of those words pair through the addresses at their intersection.
-/

namespace QLDPCEncoding

open QEC.Coding

noncomputable section

variable {A B C G : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype G]
  [DecidableEq A] [DecidableEq B]

namespace SeparatedEndpoints

def freeLabels (S : SeparatedEndpoints A G) : Finset A :=
  Finset.univ \ (S.pivot false ∪ S.pivot true)

@[simp] theorem mem_freeLabels (S : SeparatedEndpoints A G) (a : A) :
    a ∈ S.freeLabels ↔ a ∉ S.pivot false ∪ S.pivot true := by
  simp [freeLabels]

end SeparatedEndpoints

/-- The classical code on a physical line, with both endpoints imposed. -/
def endpointLineCode (T : Bool → Line A G →ₗ[Bit] Line C G) : LinearCode Bit (A × G) :=
  ⟨LinearMap.ker (T false) ⊓ LinearMap.ker (T true)⟩

theorem endpointLineCode_apply_eq_zero (T : Bool → Line A G →ₗ[Bit] Line C G)
    (w : (endpointLineCode T).carrier) (i : Bool) : T i w.val = 0 := by
  cases i
  · exact LinearMap.mem_ker.mp w.property.1
  · exact LinearMap.mem_ker.mp w.property.2

namespace IdentifiedEndpoints

variable {T : Bool → Line A G →ₗ[Bit] Line C G} (S : IdentifiedEndpoints T)

private theorem endpoint_zero_iff (i : Bool) (x : Line A G) :
    T i (S.separated.changeOfBasis x) = 0 ↔ selectLine (S.separated.pivot i) x = 0 := by
  have he := DFunLike.congr_fun (S.separated.separates i) x
  rw [S.endpoint_eq i] at he
  change relabelLine (S.labels i) (T i (S.separated.changeOfBasis x)) =
    selectLine (S.separated.pivot i) x at he
  constructor
  · intro h
    rw [← he, h, map_zero]
  · intro h
    apply (relabelLine (S.labels i)).injective
    rw [he, h, map_zero]

theorem changeOfBasis_mem_endpointLineCode (x : Line A G) :
    S.separated.changeOfBasis x ∈ (endpointLineCode T).carrier ↔
      ∀ a ∉ S.separated.freeLabels, ∀ g, x (a, g) = 0 := by
  change (_ ∈ LinearMap.ker (T false) ∧ _ ∈ LinearMap.ker (T true)) ↔ _
  simp only [LinearMap.mem_ker, S.endpoint_zero_iff]
  constructor
  · rintro ⟨h₀, h₁⟩ a ha g
    have hm : a ∈ S.separated.pivot false ∪ S.separated.pivot true :=
      not_not.mp ((not_congr (S.separated.mem_freeLabels a)).mp ha)
    rcases Finset.mem_union.mp hm with hf | ht
    · exact congrFun h₀ (⟨a, hf⟩, g)
    · exact congrFun h₁ (⟨a, ht⟩, g)
  · intro hx
    have hk (i : Bool) : selectLine (S.separated.pivot i) x = 0 := by
      funext ⟨a, g⟩
      apply hx a.val _ g
      intro ha
      have he := (S.separated.mem_freeLabels a.val).mp ha
      cases i
      · exact he (Finset.mem_union_left _ a.property)
      · exact he (Finset.mem_union_right _ a.property)
    exact ⟨hk false, hk true⟩

theorem changeOfBasis_symm_apply_free (a : S.separated.freeLabels) (x : Line A G) (g : G) :
    S.separated.changeOfBasis.symm x (a.val, g) = x (a.val, g) := by
  have h := S.fixes_free a.val ((S.separated.mem_freeLabels a.val).mp a.property)
    (S.separated.changeOfBasis.symm x) g
  rw [LinearEquiv.apply_symm_apply] at h
  exact h.symm

/-- The unique completion of a word specified at the free physical coordinates. -/
def completeLine : Line S.separated.freeLabels G ≃ₗ[Bit] (endpointLineCode T).carrier where
  toFun x := ⟨S.separated.changeOfBasis (padLine S.separated.freeLabels x), by
    apply (S.changeOfBasis_mem_endpointLineCode _).mpr
    intro a ha g
    simp [padLine_apply, ha]⟩
  invFun x := selectLine S.separated.freeLabels x.val
  left_inv x := by
    funext ⟨a, g⟩
    change S.separated.changeOfBasis (padLine S.separated.freeLabels x) (a.val, g) = x (a, g)
    rw [S.fixes_free a.val ((S.separated.mem_freeLabels a.val).mp a.property)]
    exact congrFun (selectLine_padLine S.separated.freeLabels x) (a, g)
  right_inv x := by
    apply Subtype.ext
    apply S.separated.changeOfBasis.symm.injective
    change S.separated.changeOfBasis.symm (S.separated.changeOfBasis
      (padLine S.separated.freeLabels (selectLine S.separated.freeLabels x.val))) = _
    rw [LinearEquiv.symm_apply_apply]
    have hx : S.separated.changeOfBasis (S.separated.changeOfBasis.symm x.val) ∈
        (endpointLineCode T).carrier := by simpa only [LinearEquiv.apply_symm_apply] using x.property
    have hz := (S.changeOfBasis_mem_endpointLineCode _).mp hx
    funext ⟨a, g⟩
    by_cases ha : a ∈ S.separated.freeLabels
    · rw [padLine_apply, dif_pos ha, selectLine_apply, S.changeOfBasis_symm_apply_free ⟨a, ha⟩]
    · rw [padLine_apply, dif_neg ha, hz a ha g]
  map_add' x y := by
    apply Subtype.ext
    simp only [map_add, Submodule.coe_add]
  map_smul' k x := by
    apply Subtype.ext
    simp only [map_smul, RingHom.id_apply, Submodule.coe_smul]

@[simp] theorem completeLine_apply_free (x : Line S.separated.freeLabels G)
    (a : S.separated.freeLabels) (g : G) : (S.completeLine x).val (a.val, g) = x (a, g) :=
  congrFun (S.completeLine.symm_apply_apply x) (a, g)

end IdentifiedEndpoints

def placeRow (a : A) (w : Line B G) : Bits (Face A B G) :=
  fun p => if p.1 = a then w (p.2.1, p.2.2) else 0

def placeColumn (b : B) (w : Line A G) : Bits (Face A B G) :=
  fun p => if p.2.1 = b then w (p.1, p.2.2) else 0

theorem wordPairing_row_column (a : A) (b : B) (w : Line B G) (v : Line A G) :
    wordPairing (placeRow a w) (placeColumn b v) = ∑ g, w (b, g) * v (a, g) := by
  simp only [wordPairing_apply, dotProduct, Fintype.sum_prod_type]
  have he (a' : A) (b' : B) (g : G) :
      placeRow a w (a', b', g) * placeColumn b v (a', b', g) =
        if a' = a then (if b' = b then w (b', g) * v (a', g) else 0) else 0 := by
    by_cases ha : a' = a <;> by_cases hb : b' = b <;> simp [placeRow, placeColumn, ha, hb]
  simp_rw [he, Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq',
    Finset.mem_univ, if_true]

section UnitCompletions

variable {D : Type} [Fintype D] [DecidableEq G]
variable {T : Bool → Line A G →ₗ[Bit] Line C G} {U : Bool → Line B G →ₗ[Bit] Line D G}
variable (S : IdentifiedEndpoints T) (R : IdentifiedEndpoints U)

def completedRow (p : S.separated.freeLabels × R.separated.freeLabels × G) :
    Bits (Face A B G) :=
  placeRow p.1.val (R.completeLine (Pi.single (p.2.1, p.2.2) 1)).val

def completedColumn (p : S.separated.freeLabels × R.separated.freeLabels × G) :
    Bits (Face A B G) :=
  placeColumn p.2.1.val (S.completeLine (Pi.single (p.1, p.2.2) 1)).val

/-- Unit-completion representatives have the identity commutation pairing. -/
theorem wordPairing_completedRow_completedColumn
    (p q : S.separated.freeLabels × R.separated.freeLabels × G) :
    wordPairing (completedRow S R p) (completedColumn S R q) = if p = q then 1 else 0 := by
  rcases p with ⟨a, b, g⟩
  rcases q with ⟨a', b', h⟩
  rw [completedRow, completedColumn, wordPairing_row_column]
  simp only [IdentifiedEndpoints.completeLine_apply_free, Pi.single_apply, Prod.mk.injEq]
  by_cases ha : a = a'
  · subst a'
    by_cases hb : b = b'
    · subst b'
      by_cases hgh : g = h
      · subst h
        simp [Finset.sum_ite_eq']
      · have hz : ∀ j : G,
            (if j = g then (1 : Bit) else 0) * (if j = h then 1 else 0) = 0 := by
          intro j
          by_cases hj : j = g <;> simp [hj, hgh]
        simp [hz, hgh]
    · simp [hb, Ne.symm hb]
  · simp [ha]

end UnitCompletions

section LogicalRepresentatives

variable {D : Type} [Fintype D]
variable (T : Bool → Line A G →ₗ[Bit] Line C G) (U : Bool → Line B G →ₗ[Bit] Line D G)

theorem placeRow_mem_zDual (a : A) (w : (endpointLineCode U).carrier) :
    placeRow a w.val ∈ (⟨zTerm (T true) (U false) ⊔ zTerm (T false) (U true)⟩ :
      LinearCode Bit (Face A B G)).dual.carrier := by
  have h (i : Bool) : rightLine (U i) (placeRow a w.val) = 0 := by
    funext ⟨a', d, g⟩
    rw [rightLine_apply]
    by_cases ha : a' = a
    · simp [placeRow, ha, endpointLineCode_apply_eq_zero U w i]
    · simp only [placeRow, ha, if_false]
      exact congrFun ((U i).map_zero) (d, g)
  have hp (i j : Bool) (z : Bits (Face A B G)) (hz : z ∈ zTerm (T i) (U j)) :
      wordPairing (placeRow a w.val) z = 0 := by
    rcases hz with ⟨y, _, rfl⟩
    rw [wordPairing_apply, dotProduct_comm, ← wordPairing_apply, ← transpose_rightLine,
      wordPairing_wordLinearMapTranspose, h j, map_zero]
  apply (LinearCode.mem_dual _ _).mpr
  intro z hz
  rcases Submodule.mem_sup.mp hz with ⟨z₀, hz₀, z₁, hz₁, rfl⟩
  rw [map_add, hp true false _ hz₀, hp false true _ hz₁, add_zero]

theorem placeColumn_mem_xDual (b : B) (w : (endpointLineCode T).carrier) :
    placeColumn b w.val ∈ (⟨xTerm (T false) (U false) ⊔ xTerm (T true) (U true)⟩ :
      LinearCode Bit (Face A B G)).dual.carrier := by
  have h (i : Bool) : leftLine (T i) (placeColumn b w.val) = 0 := by
    funext ⟨c, b', g⟩
    rw [leftLine_apply]
    by_cases hb : b' = b
    · simp [placeColumn, hb, endpointLineCode_apply_eq_zero T w i]
    · simp only [placeColumn, hb, if_false]
      exact congrFun ((T i).map_zero) (c, g)
  have hp (i j : Bool) (x : Bits (Face A B G)) (hx : x ∈ xTerm (T i) (U j)) :
      wordPairing (placeColumn b w.val) x = 0 := by
    rcases hx with ⟨y, _, rfl⟩
    rw [wordPairing_apply, dotProduct_comm, ← wordPairing_apply, ← transpose_leftLine,
      wordPairing_wordLinearMapTranspose, h i, map_zero]
  apply (LinearCode.mem_dual _ _).mpr
  intro x hx
  rcases Submodule.mem_sup.mp hx with ⟨x₀, hx₀, x₁, hx₁, rfl⟩
  rw [map_add, hp false false _ hx₀, hp true true _ hx₁, add_zero]

end LogicalRepresentatives

end

end QLDPCEncoding
