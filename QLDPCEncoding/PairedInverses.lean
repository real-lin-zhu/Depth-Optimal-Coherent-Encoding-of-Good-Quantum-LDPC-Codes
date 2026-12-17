import QLDPCEncoding.RecipeCompiler
import QLDPCEncoding.PivotEstimate

namespace QLDPCEncoding.AddressLevel.Recipe.Bundle
open FastLine AdditiveFFT TailProjection
attribute [local instance] AddressLevel.eqX

variable {I A G : Type} [Fintype I] [DecidableEq I] [Fintype A] [DecidableEq A]
    {t r a : ℕ} {R : Recipe A} (B : Bundle I t R)
    (rows : Fin r ≃ I) (labels : Fin a ≃ A) {flip : A → A} {H J : Matrix I A Bit}

def solve (D : PivotPattern flip H) (gen : A → B.level.X) :=
  letI := B.issued.finite
  letI := B.level.ops.group B.issued.legal
  FastLine.invert rows (D.normal⁻¹).val B.level.ops.unit
    (WireOrder.numbered B.level.order).toVisitOrder B.layers (D.shifts rows labels gen)

def both (D : PivotPattern flip H) (E : PivotPattern flip J) := do
  let x ← B.solve rows labels D B.level.label
  let z ← B.solve rows labels E (B.level.ops.inv ∘ B.level.label)
  pure (x,z)

variable [Group G] [Fintype G] [DecidableEq G] (hh : 0 < R.height)
    (L : PairedLabels A G) (hf : L.inverse = flip) (hG : IsPGroup 2 G)
    (e : B.level.X ≃ G) (ho : B.level.ops.Models e)

include hh ho in
theorem solve_spec (D : PivotPattern flip H) (gen : A → B.level.X)
    (he : ∀ i, e (gen i) = L.generator i) :
    ∃ c u, B.solve rows labels D gen = some c ∧
      Issued (relabelRows ((Equiv.refl I).prodCongr e) c)
        (regularLine ((D.atGroup L hf hG).pivot⁻¹).val) u ∧
      (Fintype.card I ≤ t →
        PivotEstimate (Fintype.card I) (Fintype.card A) (R.height-1) (Fintype.card G) u) := by
  let _ := B.issued.finite
  let _ := B.level.ops.group B.issued.legal
  obtain ⟨cost,hc,hs⟩ := B.correct hh
  have hp := invert_spec rows (D.normal⁻¹).val (B.level.ops.decode e ho)
    (D.atGroup L hf hG).pivot (D.normal_spec L hf hG)
    (WireOrder.numbered B.level.order).toVisitOrder B.layers cost hc
    (D.shifts rows labels gen) hG (D.shifts_spec L hf hG rows labels gen e he)
  obtain ⟨c,hc,hi⟩ := hp
  refine ⟨c,_,hc,hi,fun hr => ?_⟩
  exact estimatePivot (B.level.ops.decode e ho) (D.atGroup L hf hG) cost
    (D.shifts rows labels gen) _ (hs hr _) (D.shifts_spec L hf hG rows labels gen e he)

include hh ho in
theorem both_spec (D : PivotPattern flip H) (E : PivotPattern flip J)
    (he : ∀ i, e (B.level.label i) = L.generator i) :
    let f := (Equiv.refl I).prodCongr e
    ∃ x z u v, B.both rows labels D E = some (x,z) ∧
      Issued (relabelRows f x) (regularLine ((D.atGroup L hf hG).pivot⁻¹).val) u ∧
      Issued (relabelRows f z)
        (regularLine ((E.atGroup L.reverseTranslations hf hG).pivot⁻¹).val) v ∧
      (Fintype.card I ≤ t →
        PivotEstimate (Fintype.card I) (Fintype.card A) (R.height-1) (Fintype.card G) u ∧
        PivotEstimate (Fintype.card I) (Fintype.card A) (R.height-1) (Fintype.card G) v) := by
  obtain ⟨x,u,hx,hi,hu⟩ := B.solve_spec rows labels hh L hf hG e ho D B.level.label he
  have hr (i : A) : e ((B.level.ops.inv ∘ B.level.label) i) =
      L.reverseTranslations.generator i := by
    rw [Function.comp_apply,ho.inv,he]; rfl
  obtain ⟨z,v,hz,hj,hv⟩ := B.solve_spec rows labels hh L.reverseTranslations hf hG e ho E _ hr
  exact ⟨x,z,u,v,by rw [both,hx,hz]; rfl,hi,hj,fun hr => ⟨hu hr,hv hr⟩⟩

end QLDPCEncoding.AddressLevel.Recipe.Bundle
