import QLDPCEncoding.RoutedEncoder
import QLDPCEncoding.ShearBudget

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

theorem routing_cost (t : ℕ) (ht : 256 ≤ t) (hh : 0 < R.height) (w : ℕ) :
    let B := R.assemble rows t ht ok
    let a := Fintype.card A
    let n := a*(a*B.level.n)
    ∀ ls, B.encode rows labels D E p q m k = some ls →
    Nat.clog 2 (ls.flatten.length+n) ≤ w →
    ∃ y, B.routedEncode rows labels D E p q m k w = some y ∧
      y.value = ls.map (List.map (SparseReadout.point (faceOrder labels B.level).symm)) ∧
      y.work ≤ PivotPattern.routingBound n a ls.flatten.length ls.length w
        (directoryBound R.height (Fintype.card I) B.level.n n) := by
  intro B a n ls hl hw
  let _ := B.issued.finite
  let _ := B.level.ops.group B.issued.legal
  let d := (Equiv.refl I).prodCongr (Equiv.refl B.level.X)
  obtain ⟨x,z,y,he,hy,hv,hc⟩ := B.routedEncode_spec rows labels D E p q m k w Fintype.card_pos hl
  obtain ⟨hx,hz⟩ := R.both_visits ok rows labels t ht hh D E x z he
  unfold Bundle.encode at hl
  rw [he] at hl
  let f := directoryBound R.height (Fintype.card I) B.level.n
  have hf : Monotone f := fun _ _ h => Nat.mul_le_mul_left _ (Nat.add_le_add_left h _)
  have hn : Fintype.card (Face A A B.level.X) = n :=
    (Fintype.card_congr (faceOrder labels B.level).symm).trans (Fintype.card_fin _)
  refine ⟨y,hy,hv,hc.trans ?_⟩
  rw [← hn] at hw ⊢
  exact D.routingBound_spec p rows labels B.level.order B.level.label w E q m k
    (relabelRows d x) (relabelRows d z) hl hw f hf hx hz

end QLDPCEncoding.AddressLevel.Recipe
