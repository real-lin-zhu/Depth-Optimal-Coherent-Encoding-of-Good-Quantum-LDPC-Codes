import QLDPCEncoding.NumericWidth
import QLDPCEncoding.EncoderSpace
import QLDPCEncoding.EndpointPivots

namespace QLDPCEncoding.PivotPattern
open SparseReadout AdditiveFFT FastLine TailProjection
variable {A I G : Type} [Fintype A] [DecidableEq A] [Fintype I] [DecidableEq I]
    [Group G] [Fintype G] [DecidableEq G] {H : Matrix I A Bit} {flip : A → A}
    (D : PivotPattern flip H) (s : D.Split)
    (rows : Fin (Fintype.card I) ≃ I) (labels : Fin (Fintype.card A) ≃ A)
    {n : ℕ} (go : Fin n ≃ G) (gen : A → G) (c : TailImage (I × G))

theorem line_extent :
    NumericRows.extent (callOrder rows go).items.length (NumericRows.ofRows (callOrder rows go) c)
      ≤ D.lineBound s rows go c := by
  have h : (callOrder rows go).items.length = Fintype.card (I × G) :=
    (WireOrder.labels (callOrder rows go)).length
  change 2*(callOrder rows go).items.length+c.1.order.tag.bound ≤
    Fintype.card (↥D.inputs × G)+(Fintype.card (I × G)+(Fintype.card (I × G)+
      (Fintype.card (I × G)+c.1.order.tag.bound)))
  omega

end QLDPCEncoding.PivotPattern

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

theorem pivot_width (t : ℕ) (ht : 256 ≤ t) (hh : 0 < R.height) (hrt : Fintype.card I ≤ t) :
    let B := R.assemble rows t ht ok
    let a := Fintype.card A
    let n := a*(a*B.level.n)
    ∀ ls, B.encode rows labels D E p q m k = some ls →
    ∀ cap : ℕ, ls.flatten.length ≤ cap →
    let w := routingWidth B.level.n (cap+n)
    ∃ u v, R.pivotEndpoints ok rows labels t ht D E = some (u,v) ∧
      NumericRows.Bounded (2^w) u.value ∧ NumericRows.Bounded (2^w) v.value := by
  intro B a n ls hl cap hcap w
  let _ := B.issued.finite
  let _ := B.level.ops.group B.issued.legal
  obtain ⟨x,z,_,he,hx,hz,_⟩ := R.routing_with_width ok rows labels D E p q m k t ht hh ls hl cap hcap
  obtain ⟨u,v,hu,hvu,hvv,_⟩ := R.pivotEndpoints_spec ok rows labels t ht D E hh hrt x z he
  refine ⟨u,v,hu,?_⟩
  rw [hvu,hvv]
  exact ⟨NumericRows.bounded_ofRows _ _ ((D.line_extent p rows B.level.order x).trans hx),
    NumericRows.bounded_ofRows _ _ ((E.line_extent q rows B.level.order z).trans hz)⟩

end QLDPCEncoding.AddressLevel.Recipe
