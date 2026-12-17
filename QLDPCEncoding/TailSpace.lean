import QLDPCEncoding.RankSpace

namespace QLDPCEncoding.AdditiveFFT.WireOrder

/-- Unoccupied key ranges may require an additive allowance even on empty supports. -/
def FitsWith {X : Type} (x : WireOrder X) (b c : ℕ) := x.tag.bound ≤ b*(x.size+c)

variable {X Y : Type} {x : WireOrder X} {y : WireOrder Y} {b c d : ℕ}

theorem Fits.exactSpace (h : x.Fits b) : x.FitsWith b 0 := by
  unfold FitsWith
  rw [Nat.add_zero]
  exact h

theorem FitsWith.sum (hx : x.FitsWith b c) (hy : y.FitsWith b d) :
    (x.append y).FitsWith b (c+d) := by
  unfold FitsWith
  rw [append_size,show x.size+y.size+(c+d) = x.size+c+(y.size+d) by omega, mul_add]
  exact Nat.add_le_add hx hy

theorem FitsWith.copies (hx : x.Fits 1) (hy : y.FitsWith b c) :
    (x.pairs y).FitsWith b (x.size*c) := by
  unfold Fits at hx
  rw [one_mul] at hx
  unfold FitsWith
  rw [pairs_size,← mul_add,mul_left_comm b]
  exact Nat.mul_le_mul hx hy

theorem FitsWith.absorb (h : x.FitsWith b c) (hc : c ≤ 2*x.size) :
    x.Fits (b*3) := by
  change _ ≤ b*3*x.size
  rw [mul_assoc]
  exact h.trans (Nat.mul_le_mul_left _ (by omega))

end QLDPCEncoding.AdditiveFFT.WireOrder

namespace QLDPCEncoding.TailProjection
open AdditiveFFT WireOrder
variable {I J G : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  (E : Finset (Finset I)) {m L p k : ℕ} {D : ℝ} (order : Fin m ≃ I)
  (hm : 1 ≤ m) (hl : L = Nat.clog 2 (m+2)) (hk : D = (m:ℝ)/2-k)
  (hd : 128*Real.sqrt m*L ≤ D)

private theorem maskSpace (m : ℕ) : 2^m ≤ 2*forestFactor m m :=
  (show 2^m ≤ forestFactor m m from Nat.le_mul_of_pos_right _ Nat.one_le_two_pow).trans (Nat.le_mul_of_pos_left _ (by decide))

include hm hl hk hd in
theorem coordinate_space (plan : TailPlan E k)
    {a : EvalTree.AdderImage E (Finset I)} (ha : coordinateLayers E order plan = some a) :
    a.1.order.FitsWith (2*forestFactor m m) 1 := by
  cases plan with
  | low hc he =>
    change forwardLayers order E he = some a at ha
    have hz := congrArg (Option.map fun q : EvalTree.AdderImage E (Finset I) =>
      (⟨q.1,q.2,BorrowedReadout.transposeRows (supportOrder order E)
        (WireOrder.masks order).toVisitOrder q.2⟩ : EvaluationLayers E)) ha
    have hf : a.1.order.Fits (forestFactor m m) := (evaluationSpace order E he hm hl hk hd hz).1
    exact Nat.le_trans hf (Nat.mul_le_mul (Nat.le_mul_of_pos_left _ (by decide)) (Nat.le_succ _))
  | high hc he =>
    cases ha
    apply Nat.le_trans _ (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
    change 2^m+(2^m+0) ≤ 2*forestFactor m m
    rw [add_zero,← two_mul]
    exact Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_right _ Nat.one_le_two_pow)

variable [Nonempty J] (jo : Fin (Fintype.card J) ≃ J)
    (x : J → J → Bits (Finset I)) (hp : channels J I ≤ 2^p)

set_option synthInstance.maxSize 8192
set_option maxHeartbeats 900000 in
include hm hl hk hd in
theorem tail_layers_space [CommGroup G] [Fintype G] [DecidableEq G]
    (e : Finset I ≃ G) (plan : TailPlan E k) {y : TailImage (J × G)}
    (h : tailLayers E e order jo x hp plan = some y) :
    y.1.order.Fits (2*forestFactor m m*3) := by
  unfold tailLayers at h
  obtain ⟨a,ha,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨c,hc,h⟩ := Option.bind_eq_some_iff.mp h
  let b := (middleLayers E order jo x hp plan).1
  let o := supportOrder order E
  have ht : y.1 = tailBank E o jo order a.1 b c.1 :=
    congrArg Sigma.fst (Option.some.inj h).symm
  rw [ht]
  let j := numbered jo
  have hj : j.Fits 1 := denseNumbered jo
  have hi : Fintype.card I = m := (Fintype.card_congr order.symm).trans (Fintype.card_fin _)
  have hb : b.order.Fits (2*forestFactor m m) := by
    have hq : 2^Fintype.card I ≤ 2*forestFactor m m := by rw [hi]; exact maskSpace m
    cases plan with
    | low _ _ => exact (rank_fits E o jo p).mono hq
    | high _ _ => exact (high_fits E o jo p).mono hq
  have hu := coordinate_space E order hm hl hk hd plan ha
  have hv := coordinate_space (dual E) order hm hl hk hd plan.other hc
  have hq : 1 ≤ 2*forestFactor m m := Nat.one_le_two_pow.trans (maskSpace m)
  have hw := ((labels_fit o).mono hq).exactSpace
  have hm' := ((denseMasks order).mono hq).exactSpace
  have hx := FitsWith.copies hj hw
  have hy := FitsWith.copies hj (hm'.sum (hw.sum hu))
  apply (hx.sum (hy.sum (hx.sum (hb.exactSpace.sum (FitsWith.copies hj hv))))).absorb
  have hj' : j.size ≤ j.size*((masks order).size+((WireOrder.labels o).size+a.1.order.size)) :=
    Nat.le_mul_of_pos_right _ (by rw [(masks_cost order).2]; positivity)
  simp only [append_size,pairs_size,mul_zero,mul_one,zero_add,add_zero]
  omega

end QLDPCEncoding.TailProjection
