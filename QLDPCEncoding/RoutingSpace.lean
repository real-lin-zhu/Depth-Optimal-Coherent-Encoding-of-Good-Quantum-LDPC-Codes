import QLDPCEncoding.PivotSpace
import QLDPCEncoding.EncoderRoutingBudget

namespace QLDPCEncoding.FastLine
open AdditiveFFT

/-- Includes the input, target and two temporary copies in the line directory. -/
def routingWidth (groupSize records : ℕ) :=
  let m := Nat.log 2 groupSize
  (m+1)*(m+1)+m+3+Nat.clog 2 records

theorem spaceFactor_le (m : ℕ) : spaceFactor m ≤ 2^((m+1)*(m+1)+m+3) := by
  unfold spaceFactor forestFactor treeFactor
  rw [pow_add,pow_add]
  have h : 3 ≤ (4 : ℕ) := by decide
  exact (Nat.mul_le_mul_left _ h).trans_eq (by ring)

theorem routingWidth_ge (n r : ℕ) : Nat.clog 2 r ≤ routingWidth n r :=
  Nat.le_add_left _ _

theorem directory_width {X : Type} (o : WireOrder X) (n r : ℕ)
    (hf : o.Fits (spaceFactor (Nat.log 2 n))) (hs : o.size ≤ r) :
    o.tag.bound ≤ 2^routingWidth n r := by
  unfold routingWidth
  rw [pow_add]
  exact Nat.le_trans hf (Nat.mul_le_mul (spaceFactor_le _)
    (hs.trans (Nat.le_pow_clog (by decide) _)))

end QLDPCEncoding.FastLine

namespace QLDPCEncoding.SparseReadout
open AdditiveFFT FastLine WireOrder

theorem tags_width {I J W : Type} {i j : ℕ} (left : Fin i ≃ I) (right : Fin j ≃ J)
    (o : WireOrder W) (n r : ℕ) (hf : o.Fits (spaceFactor (Nat.log 2 n)))
    (hs : (tags left right o).size ≤ r) :
    (tags left right o).tag.bound ≤ 2^routingWidth n r := by
  have hp : 1 ≤ spaceFactor (Nat.log 2 n) := by
    apply Nat.succ_le_iff.mpr
    unfold spaceFactor forestFactor treeFactor
    positivity
  have hb := (denseNumbered right).mono hp
  exact directory_width _ n r (((denseNumbered left).mono hp).append
    (hb.append (hb.append (hb.append hf)))) hs

end QLDPCEncoding.SparseReadout
