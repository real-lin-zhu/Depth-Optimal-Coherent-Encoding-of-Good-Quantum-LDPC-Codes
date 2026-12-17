import QLDPCEncoding.RecipeDirectory
import QLDPCEncoding.PairedInverses

namespace QLDPCEncoding.FastLine
open AdditiveFFT TailProjection
variable {I X : Type} [Fintype I] [DecidableEq I] [Group X] [Fintype X] [DecidableEq X]
    {r : ℕ}

theorem invert_visits (rows : Fin r ≃ I) (N : Matrix I I Bit)
    (one : X) (go : VisitOrder X) (run : Generator I X) (ts : Terms I X) (d : ℕ)
    (hv : ∀ t y, run t = some y → visits y ≤ d*(1+Fintype.card I*Fintype.card X+slots y))
    {z} (he : invert rows N one go run ts = some z) :
    visits z ≤ (d+10)*(1+Fintype.card I*Fintype.card X+slots z) := by
  unfold invert at he
  obtain ⟨y,hy,rfl⟩ := Option.map_eq_some_iff.mp he
  let o := ((WireOrder.numbered rows).pairs (WireOrder.labels go)).toVisitOrder
  have hl : (WireOrder.labels o).size = Fintype.card I*Fintype.card X :=
    (WireOrder.labels o).length.trans (Fintype.card_prod _ _)
  have ho : (WireOrder.labels o).visits = 1+Fintype.card I*Fintype.card X := by
    rw [← hl]; simp [WireOrder.visits,WireOrder.labels,KeyBlock.raw,WireOrder.size]
  have h := hv _ _ hy
  have hw : WireOrder.empty.size = 0 := rfl
  have hx : WireOrder.empty.visits = 1 := rfl
  unfold visits slots at *
  simp only [thenRows,sparseRows,Bank.ordered,Bank.empty,WireOrder.append_size,
    WireOrder.append_visits,hw,hx]
  unfold o at hl ho
  rw [hl,ho,add_mul]
  simp only [mul_add] at h ⊢
  omega

end QLDPCEncoding.FastLine

namespace QLDPCEncoding.AddressLevel.Recipe
open FastLine TailProjection
attribute [local instance] AddressLevel.eqX

variable {A I : Type} [Fintype A] [DecidableEq A] [Fintype I] [DecidableEq I] [Nonempty I]
    {r a : ℕ} (R : Recipe A) (ok : R.Sound) (rows : Fin r ≃ I) (labels : Fin a ≃ A)
    {flip : A → A} {H J : Matrix I A Bit}

def directoryBound (h r n s : ℕ) := (directoryRate h (Nat.log 2 n)+10)*(1+r*n+s)

theorem solve_visits (t : ℕ) (ht : 256 ≤ t) (hh : 0 < R.height) (D : PivotPattern flip H) :
    let B := R.assemble rows t ht ok
    ∀ g z, B.solve rows labels D g = some z →
      visits z ≤ directoryBound R.height (Fintype.card I) B.level.n (slots z) := by
  intro B g z he
  let _ := B.issued.finite
  let _ := B.level.ops.group B.issued.legal
  have hl : ∀ ts y, B.layers ts = some y → visits y ≤
      directoryRate R.height (Nat.log 2 B.level.n)*(1+Fintype.card I*B.level.n+slots y) :=
    R.layers_directory rows t ht ok hh
  have hn : Fintype.card B.level.X = B.level.n :=
    (Fintype.card_congr B.level.order.symm).trans (Fintype.card_fin _)
  unfold directoryBound
  rw [← hn] at hl ⊢
  exact invert_visits rows (D.normal⁻¹).val B.level.ops.unit
    (AdditiveFFT.WireOrder.numbered B.level.order).toVisitOrder B.layers
    (D.shifts rows labels g) _ hl he

theorem both_visits (t : ℕ) (ht : 256 ≤ t) (hh : 0 < R.height)
    (D : PivotPattern flip H) (E : PivotPattern flip J) :
    let B := R.assemble rows t ht ok
    ∀ x z, B.both rows labels D E = some (x,z) →
      visits x ≤ directoryBound R.height (Fintype.card I) B.level.n (slots x) ∧
      visits z ≤ directoryBound R.height (Fintype.card I) B.level.n (slots z) := by
  intro B x z he
  unfold Bundle.both at he
  obtain ⟨u,hu,he⟩ := Option.bind_eq_some_iff.mp he
  obtain ⟨v,hv,he⟩ := Option.bind_eq_some_iff.mp he
  cases he
  exact ⟨R.solve_visits ok rows labels t ht hh D _ _ hu,
    R.solve_visits ok rows labels t ht hh E _ _ hv⟩

end QLDPCEncoding.AddressLevel.Recipe
