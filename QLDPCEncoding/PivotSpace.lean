import QLDPCEncoding.RecipeSpace
import QLDPCEncoding.PairedInverses

namespace QLDPCEncoding.FastLine
open AdditiveFFT TailProjection
variable {I X : Type} [Fintype I] [DecidableEq I] [Group X] [Fintype X] [DecidableEq X]
    {r : ℕ}

theorem invert_space (rows : Fin r ≃ I) (N : Matrix I I Bit)
    (one : X) (go : VisitOrder X) (run : Generator I X) (ts : Terms I X) (d : ℕ)
    (hv : ∀ t y, run t = some y → y.1.order.Fits (spaceFactor d))
    {z} (he : invert rows N one go run ts = some z) :
    z.1.order.Fits (spaceFactor d) := by
  unfold invert at he
  obtain ⟨y,hy,rfl⟩ := Option.map_eq_some_iff.mp he
  let o := ((WireOrder.numbered rows).pairs (WireOrder.labels go)).toVisitOrder
  have hp : 1 ≤ spaceFactor d := by
    apply Nat.succ_le_iff.mpr
    unfold spaceFactor forestFactor treeFactor
    positivity
  simp only [thenRows,sparseRows,Bank.ordered,Bank.empty]
  have hz := (WireOrder.labels_fit o).mono hp
  repeat' first | exact hz | exact hv _ y hy | exact WireOrder.fitsEmpty | apply WireOrder.Fits.append

end QLDPCEncoding.FastLine

namespace QLDPCEncoding.AddressLevel.Recipe
open FastLine TailProjection
attribute [local instance] AddressLevel.eqX

variable {A I : Type} [Fintype A] [DecidableEq A] [Fintype I] [DecidableEq I] [Nonempty I]
    {r a : ℕ} (R : Recipe A) (ok : R.Sound) (rows : Fin r ≃ I) (labels : Fin a ≃ A)
    {flip : A → A} {H J : Matrix I A Bit}

theorem solve_space (t : ℕ) (ht : 256 ≤ t) (hh : 0 < R.height) (D : PivotPattern flip H) :
    let B := R.assemble rows t ht ok
    ∀ g z, B.solve rows labels D g = some z →
      z.1.order.Fits (spaceFactor (Nat.log 2 B.level.n)) := by
  intro B g z he
  let _ := B.issued.finite
  let _ := B.level.ops.group B.issued.legal
  have hl := R.layers_space rows t ht ok hh
  exact invert_space rows (D.normal⁻¹).val B.level.ops.unit
    (AdditiveFFT.WireOrder.numbered B.level.order).toVisitOrder B.layers
    (D.shifts rows labels g) _ hl he

theorem both_space (t : ℕ) (ht : 256 ≤ t) (hh : 0 < R.height)
    (D : PivotPattern flip H) (E : PivotPattern flip J) :
    let B := R.assemble rows t ht ok
    ∀ x z, B.both rows labels D E = some (x,z) →
      x.1.order.Fits (spaceFactor (Nat.log 2 B.level.n)) ∧
      z.1.order.Fits (spaceFactor (Nat.log 2 B.level.n)) := by
  intro B x z he
  unfold Bundle.both at he
  obtain ⟨u,hu,he⟩ := Option.bind_eq_some_iff.mp he
  obtain ⟨v,hv,he⟩ := Option.bind_eq_some_iff.mp he
  cases he
  exact ⟨R.solve_space ok rows labels t ht hh D _ _ hu,
    R.solve_space ok rows labels t ht hh E _ _ hv⟩

end QLDPCEncoding.AddressLevel.Recipe
