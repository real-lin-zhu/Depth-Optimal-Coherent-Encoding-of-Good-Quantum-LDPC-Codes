import QLDPCEncoding.RecipeTrace
import QLDPCEncoding.PivotWidth

namespace QLDPCEncoding.FastLine.NumericRows

def SolveTrace (w level n : ℕ) (z : Counted NumericRows) :=
  ∃ a b c d, z.value = compose n a b ∧ BranchTrace w level n b c ∧
    TranslationPass w n a d ∧ c + d + composeWork w n a b ≤ z.work * recordPrice w

theorem solveTrace_of_compose {w level n : ℕ} (a b : Counted NumericRows)
    (tb : TranslationBudget w n a.value a.work)
    (ha : WellFormed n a.value) (hb : WellFormed n b.value)
    (ht : Traced w level n b) (he : extent n (compose n a.value b.value) ≤ 2^w) :
    SolveTrace w level n ⟨compose n a.value b.value,
      b.work+a.work+(compose n a.value b.value).volume⟩ := by
  obtain ⟨c,hc,hw⟩ := ht ((compose_extent _ _ _).2.trans he)
  obtain ⟨d,hd,hbnd⟩ := tb
  refine ⟨_,_,c,d,rfl,hc,hd,?_⟩
  dsimp only
  rw [Nat.add_mul,Nat.add_mul]
  apply Nat.add_le_add (Nat.add_le_add hw hbnd)
  simpa only [emit,one_mul,mul_one] using composeWork_le ha hb he

end QLDPCEncoding.FastLine.NumericRows

namespace QLDPCEncoding.AddressLevel.Recipe
open FastLine AdditiveFFT TailProjection
attribute [local instance] AddressLevel.eqX
variable {A I : Type} [Fintype A] [DecidableEq A] [Fintype I] [DecidableEq I] [Nonempty I]
    {r a : ℕ} (R : Recipe A) (ok : R.Sound) (rows : Fin r ≃ I) (labels : Fin a ≃ A)
    {flip : A → A} {H J : Matrix I A Bit}
    (t : ℕ) (ht : 256 ≤ t) (D : PivotPattern flip H) (E : PivotPattern flip J)


open FastLine.NumericRows

theorem solve_trace (hh : 0 < R.height) (hrt : r ≤ t) (records : ℕ) :
    let B := R.assemble rows t ht ok
    let w := routingWidth B.level.n records
    ∀ gen y, B.solve rows labels D gen = some y →
    ∀ z, R.solveEndpoints ok rows labels t ht D gen = some z →
      extent (r*B.level.n) z.value ≤ 2^w → SolveTrace w R.height (r*B.level.n) z := by
  intro B w gen y hy out ho he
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

  have hlen : (numericOrder o).items.length = r*B.level.n := (Ordinals.numbered o).length
  have hu : WellFormed (r*B.level.n) u.value := by
    unfold u
    rw [ue,← translations_spec]
    have hf := WellFormed.ofRows (numericOrder o) (sparseRows g ts)
    rw [hlen] at hf
    exact hf
  have hb : WellFormed (r*B.level.n) z.value := by
    rw [hv,← hlen]
    exact WellFormed.ofRows _ _
  have htrace := R.trace_run rows t ht ok hh hrt records _ _ hc z hz
  unfold solveEndpoints at ho
  dsimp only at ho
  rw [hz] at ho
  cases ho
  have hn : r*B.level.n ≤ 2^(w+1) := by
    have hx : 2*(r*B.level.n)+(compose (r*B.level.n) u.value z.value).span ≤ 2^w := he
    rw [pow_succ]
    omega
  exact solveTrace_of_compose u z (productBudget ar rows B.level.order ts w hn) hu hb htrace he

end QLDPCEncoding.AddressLevel.Recipe
