import QLDPCEncoding.EndpointSizes
import QLDPCEncoding.LayoutMeter

namespace QLDPCEncoding.FastLine
open AdditiveFFT TailProjection

/-- Reindex touches each endpoint once. Scratch endpoints need no product.
Both source and target are charged the forward conversion limit. -/
def forwardCharge (price : ℕ) (x : Counted NumericRows) : Counted NumericRows :=
  ⟨x.value,x.work+price*(2*x.value.layers.flatten.length)⟩

theorem forwardCharge_le {I : Type} [DecidableEq I] {o : VisitOrder I}
    {y : TailImage I} {x : Counted NumericRows} {s m : ℕ} (price : ℕ)
    (he : x.value = NumericRows.ofRows o y)
    (hw : x.work+s ≤ 3*passBudget m y.2.flatten.length y.2.length) :
    (forwardCharge price x).work+s ≤ (price+1)*(3*passBudget m y.2.flatten.length y.2.length) := by
  have hl : x.value.layers.flatten.length = y.2.flatten.length := by
    rw [he]
    simp [NumericRows.ofRows,NumericRows.points,← List.map_flatten]
  have hg : 2*y.2.flatten.length ≤ 3*passBudget m y.2.flatten.length y.2.length := by
    unfold passBudget
    apply Nat.le_trans _ (Nat.le_mul_of_pos_left _ (by decide))
    apply Nat.le_trans _ (Nat.le_mul_of_pos_right _ (by positivity))
    exact (Nat.le_add_left _ _).trans (Nat.le_add_right _ _)
  unfold forwardCharge
  dsimp only
  rw [hl,add_mul price,one_mul]
  have := Nat.mul_le_mul_left price hg
  omega

/-- Both inputs of a sparse gate require the inverse layout. Each call
uses one inversion and one multiplication. -/
def backwardCharge (q len price : ℕ) := len*(q*(4*price))

theorem backwardCharge_le {q len price work : ℕ}
    (hw : work ≤ len*(q*(price+4))) :
    work+backwardCharge q len price ≤ len*(q*(5*price+4)) := by
  apply (Nat.add_le_add_right hw _).trans_eq
  unfold backwardCharge
  ring

end QLDPCEncoding.FastLine
