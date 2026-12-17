import QLDPCEncoding.EndpointRecipe
import QLDPCEncoding.PairedInverses

namespace QLDPCEncoding.AddressLevel.Recipe
open FastLine AdditiveFFT TailProjection
attribute [local instance] AddressLevel.eqX
variable {A I : Type} [Fintype A] [DecidableEq A] [Fintype I] [DecidableEq I] [Nonempty I]
    {r a : ℕ} (R : Recipe A) (ok : R.Sound) (rows : Fin r ≃ I) (labels : Fin a ≃ A)
    {flip : A → A} {H J : Matrix I A Bit}
    (t : ℕ) (ht : 256 ≤ t) (D : PivotPattern flip H) (E : PivotPattern flip J)

def Bundle.columnWork {R : Recipe A} {t : ℕ} (B : Bundle I t R) (r a : ℕ) :=
  (R.height+1)*stepCharge B.level.n (r*r*(a+1)) (issuedMeter B.numbered).bound

def solveEndpoints (gen : A → (R.assemble rows t ht ok).level.X) : Option (Counted NumericRows) :=
  let B := R.assemble rows t ht ok
  letI := B.level.ops.group B.issued.legal
  let o := finProdFinEquiv.symm.trans (rows.prodCongr B.level.order)
  let ar := InverseListing.arithmetic (issuedMeter B.numbered) B.issued.legal
  let a := NumericRows.scanTranslations ar o (numericOrder B.level.order)
    (binaryList rows (D.normal⁻¹).val B.level.ops.unit)
  ((R.endpointCall rows t ht ok).run (D.shifts rows labels gen)).map fun z =>
    let y := NumericRows.compose (r*B.level.n) a.value z.value
    ⟨y,z.work+a.work+y.volume⟩

def pivotEndpoints :=
  let B := R.assemble rows t ht ok
  Option.map₂ Prod.mk (R.solveEndpoints ok rows labels t ht D B.level.label)
    (R.solveEndpoints ok rows labels t ht E (B.level.ops.inv ∘ B.level.label))

theorem solveEndpoints_spec (hh : 0 < R.height) (hrt : r ≤ t) :
    let B := R.assemble rows t ht ok
    ∀ gen y, B.solve rows labels D gen = some y →
      ∃ z, R.solveEndpoints ok rows labels t ht D gen = some z ∧
        z.value = NumericRows.ofRows (callOrder rows B.level.order) y ∧
        z.work ≤ ((issuedMeter B.numbered).bound+1)*callBudget (R.height+1) B.level.n y.2.flatten.length y.2.length + B.columnWork r a := by
  intro B gen y hy
  let _ := B.issued.finite
  let _ := B.level.ops.group B.issued.legal
  let g := numericOrder B.level.order
  let o := finProdFinEquiv.symm.trans (rows.prodCongr B.level.order)
  let ts := binaryList rows (D.normal⁻¹).val B.level.ops.unit
  unfold Bundle.solve invert at hy
  obtain ⟨c,hc,rfl⟩ := Option.map_eq_some_iff.mp hy
  obtain ⟨z,hz,hv,hw⟩ := R.endpointCall_spec rows t ht ok hh hrt _ _ hc
  let ar := InverseListing.arithmetic (issuedMeter B.numbered) B.issued.legal
  let u := NumericRows.scanTranslations ar o g ts
  obtain ⟨ue,uw⟩ := NumericRows.scanTranslations_spec ar o g ts
  let y := thenRows ((WireOrder.numbered rows).pairs (WireOrder.labels g)).toVisitOrder
    (sparseRows g ts) c
  have ve : NumericRows.compose (r*B.level.n) u.value z.value =
      NumericRows.ofRows (numericOrder o) y := by
    have hq := product_order rows B.level.order
    unfold u y
    rw [ue]
    unfold g
    rw [hq,NumericRows.compose_spec,NumericRows.translations_spec,hv,
      show (numericOrder o).items.length = r*B.level.n from (Ordinals.numbered o).length]
    rfl
  unfold solveEndpoints
  dsimp only
  rw [hz]
  refine ⟨_,rfl,ve,?_⟩
  change z.work+u.work+(NumericRows.compose (r*B.level.n) u.value z.value).volume ≤
    ((issuedMeter B.numbered).bound+1)*callBudget (R.height+1) B.level.n y.2.flatten.length y.2.length + B.columnWork r a
  rw [ve,NumericRows.volume_ofRows]
  have hs : ts.length ≤ r*r*(a+1) := by
    unfold ts binaryList
    apply (OrderedTranslationTerms.length_terms_le _ _ _ _ _).trans
    simp [OrderedTranslationTerms.enumerate,Nat.mul_add]
  have hu : u.work ≤ stepCharge B.level.n (r*r*(a+1)) (issuedMeter B.numbered).bound := by
    rw [show g.items.length = B.level.n from (Ordinals.numbered B.level.order).length] at uw
    apply uw.trans
    apply (Nat.mul_le_mul_right _ hs).trans
    apply le_trans _ (Nat.le_add_right _ _)
    apply le_trans _ ((Nat.le_add_left _ _).trans (stepCharge_covers _ _ _))
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by change (issuedMeter B.numbered).bound + 4 ≤ _; omega))
  have hv' : 1+(y.2.length+y.2.flatten.length) ≤
      3*passBudget (Nat.log 2 B.level.n) y.2.flatten.length y.2.length := by
    unfold passBudget
    apply Nat.le_trans _ (Nat.le_mul_of_pos_left _ (by decide))
    apply Nat.le_trans _ (Nat.le_mul_of_pos_right _ (by positivity))
    apply Nat.le_trans _ (Nat.le_add_right _ _)
    omega
  have hz' : z.work ≤ ((issuedMeter B.numbered).bound+1)*callBudget R.height B.level.n y.2.flatten.length y.2.length +
      R.height*stepCharge B.level.n (r*r*(a+1)) (issuedMeter B.numbered).bound := by
    obtain ⟨hg,hd⟩ := then_size ((WireOrder.numbered rows).pairs (WireOrder.labels g)).toVisitOrder
      (sparseRows g ts) c
    have ht' : (D.shifts rows labels gen).length ≤ r*r*(a+1) := by
      unfold PivotPattern.shifts OrderedTranslationTerms.shiftedTerms
      apply (OrderedTranslationTerms.length_terms_le _ _ _ _ _).trans
      simp [OrderedTranslationTerms.enumerate,Nat.mul_add]
    exact hw.trans (Nat.add_le_add
      (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (passBudget_mono hg hd))))
      (Nat.mul_le_mul_left _ (stepCharge_mono le_rfl ht' le_rfl)))

  unfold Bundle.columnWork
  unfold callBudget at hz' ⊢
  have hp := hv'.trans (Nat.le_mul_of_pos_left _ (by omega : 0 < (issuedMeter B.numbered).bound+1))
  rw [Nat.succ_mul R.height,Nat.succ_mul R.height, Nat.mul_add ((issuedMeter B.numbered).bound+1)]
  omega

theorem pivotEndpoints_spec (hh : 0 < R.height) (hrt : r ≤ t) :
    let B := R.assemble rows t ht ok
    let o := callOrder rows B.level.order
    ∀ x z, B.both rows labels D E = some (x,z) →
      ∃ u v, R.pivotEndpoints ok rows labels t ht D E = some (u,v) ∧
        u.value = NumericRows.ofRows o x ∧ v.value = NumericRows.ofRows o z ∧
        u.work ≤ ((issuedMeter B.numbered).bound+1)*callBudget (R.height+1) B.level.n x.2.flatten.length x.2.length + B.columnWork r a ∧
        v.work ≤ ((issuedMeter B.numbered).bound+1)*callBudget (R.height+1) B.level.n z.2.flatten.length z.2.length + B.columnWork r a := by
  intro B o x z he
  unfold Bundle.both at he
  obtain ⟨a,ha,he⟩ := Option.bind_eq_some_iff.mp he
  obtain ⟨b,hb,he⟩ := Option.bind_eq_some_iff.mp he
  cases he
  obtain ⟨u,hu,vu,wu⟩ := R.solveEndpoints_spec ok rows labels t ht D hh hrt _ _ ha
  obtain ⟨v,hv,vv,wv⟩ := R.solveEndpoints_spec ok rows labels t ht E hh hrt _ _ hb
  exact ⟨u,v,by unfold pivotEndpoints; dsimp only; rw [hu,hv];rfl,vu,vv,wu,wv⟩

end QLDPCEncoding.AddressLevel.Recipe
