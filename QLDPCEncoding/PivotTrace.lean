import QLDPCEncoding.SolveTrace

namespace QLDPCEncoding.AddressLevel.Recipe
open FastLine AdditiveFFT TailProjection
attribute [local instance] AddressLevel.eqX

variable {A I : Type} [Fintype A] [DecidableEq A] [Nonempty A]
    [Fintype I] [DecidableEq I] [Nonempty I]
    (R : Recipe A) (ok : R.Sound)
    (rows : Fin (Fintype.card I) ≃ I) (labels : Fin (Fintype.card A) ≃ A)
    {flip : A → A} {H J : Matrix I A Bit}
    (D : PivotPattern flip H) (E : PivotPattern flip J)
    (p : D.Split) (q : E.Split)
    (m : LocalPlan D.localChange⁻¹) (k : LocalPlan E.localChange)

theorem pivot_trace (t : ℕ) (ht : 256 ≤ t) (hh : 0 < R.height) (hrt : Fintype.card I ≤ t) :
    let B := R.assemble rows t ht ok
    let a := Fintype.card A
    let n := a*(a*B.level.n)
    ∀ ls, B.encode rows labels D E p q m k = some ls →
    ∀ cap : ℕ, ls.flatten.length ≤ cap →
    let w := routingWidth B.level.n (cap+n)
    ∃ u v, R.pivotEndpoints ok rows labels t ht D E = some (u,v) ∧
      NumericRows.SolveTrace w R.height (Fintype.card I*B.level.n) u ∧
      NumericRows.SolveTrace w R.height (Fintype.card I*B.level.n) v := by
  intro B a n ls hl cap hcap w
  let _ := B.issued.finite
  let _ := B.level.ops.group B.issued.legal
  obtain ⟨x,z,_,he,hx,hz,_⟩ := R.routing_with_width ok rows labels D E p q m k t ht hh ls hl cap hcap
  obtain ⟨u,v,hu,hvu,hvv,_⟩ := R.pivotEndpoints_spec ok rows labels t ht D E hh hrt x z he

  have hlen : (callOrder rows B.level.order).items.length = Fintype.card I*B.level.n :=
    (Ordinals.numbered (finProdFinEquiv.symm.trans (rows.prodCongr B.level.order))).length
  have hu' := (D.line_extent p rows B.level.order x).trans hx
  have hv' := (E.line_extent q rows B.level.order z).trans hz
  rw [hlen,← hvu] at hu'
  rw [hlen,← hvv] at hv'
  refine ⟨u,v,hu,?_⟩
  unfold Bundle.both at he
  obtain ⟨x',ha,he⟩ := Option.bind_eq_some_iff.mp he
  obtain ⟨z',hb,he⟩ := Option.bind_eq_some_iff.mp he
  unfold pivotEndpoints at hu
  dsimp only at hu
  obtain ⟨u',hu₁,_⟩ := R.solveEndpoints_spec ok rows labels t ht D hh hrt _ _ ha
  obtain ⟨v',hv₁,_⟩ := R.solveEndpoints_spec ok rows labels t ht E hh hrt _ _ hb
  rw [hu₁,hv₁] at hu
  cases hu
  exact ⟨R.solve_trace ok rows labels t ht D hh hrt (cap+n) _ _ ha _ hu₁ hu',
    R.solve_trace ok rows labels t ht E hh hrt (cap+n) _ _ hb _ hv₁ hv'⟩

end QLDPCEncoding.AddressLevel.Recipe
