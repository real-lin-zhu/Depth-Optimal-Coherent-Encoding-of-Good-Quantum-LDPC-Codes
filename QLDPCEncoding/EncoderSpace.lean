import QLDPCEncoding.LineSpace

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

theorem routing_with_width (t : ℕ) (ht : 256 ≤ t) (hh : 0 < R.height) :
    let B := R.assemble rows t ht ok
    let a := Fintype.card A
    let n := a*(a*B.level.n)
    ∀ ls, B.encode rows labels D E p q m k = some ls →
    ∀ cap : ℕ, ls.flatten.length ≤ cap →
    letI := B.issued.finite
    let w := routingWidth B.level.n (cap+n)
    ∃ x z y, B.both rows labels D E = some (x,z) ∧
      D.lineBound p rows B.level.order x ≤ 2^w ∧
      E.lineBound q rows B.level.order z ≤ 2^w ∧
       B.routedEncode rows labels D E p q m k w = some y ∧
      y.value = ls.map (List.map (SparseReadout.point (faceOrder labels B.level).symm)) ∧
      y.work ≤ PivotPattern.routingBound n a ls.flatten.length ls.length w
        (directoryBound R.height (Fintype.card I) B.level.n n) := by
  intro B a n ls hl cap hcap
  let _ := B.issued.finite
  let _ := B.level.ops.group B.issued.legal
  let w := routingWidth B.level.n (cap+n)
  obtain ⟨y,hy,hv,hc⟩ := R.routing_cost ok rows labels D E p q m k t ht hh w ls hl
    ((Nat.clog_mono_right 2 (Nat.add_le_add_right hcap n)).trans (routingWidth_ge _ _))
  obtain ⟨x,z,_,he,_⟩ := B.routedEncode_spec rows labels D E p q m k w Fintype.card_pos hl
  obtain ⟨hx,hz⟩ := R.both_space ok rows labels t ht hh D E x z he
  unfold Bundle.encode at hl
  rw [he] at hl
  let d := (Equiv.refl I).prodCongr (Equiv.refl B.level.X)
  have hn : Fintype.card (Face A A B.level.X) = n :=
    (Fintype.card_congr (faceOrder labels B.level).symm).trans (Fintype.card_fin _)
  have hr : Fintype.card (Face A A B.level.X) ≤ cap+n :=
    hn.le.trans (Nat.le_add_left _ _)
  change D.faceSchedule E p q m k rows labels B.level.order B.level.label
    (relabelRows d x) (relabelRows d z) = some ls at hl
  unfold PivotPattern.faceSchedule at hl
  obtain ⟨u,hu,hl⟩ := Option.bind_eq_some_iff.mp hl
  obtain ⟨v,hv',_⟩ := Option.bind_eq_some_iff.mp hl
  refine ⟨x,z,y,he,?_,?_,hy,hv,hc⟩
  · exact D.shear_width p rows labels B.level.order B.level.label (relabelRows d x)
      false hu _ hx hr
  · exact E.shear_width q rows labels B.level.order (fun i => (B.level.label i)⁻¹)
      (relabelRows d z) true hv' _ hz hr

end QLDPCEncoding.AddressLevel.Recipe
