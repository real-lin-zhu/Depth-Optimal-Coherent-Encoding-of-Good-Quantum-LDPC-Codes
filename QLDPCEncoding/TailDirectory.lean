import QLDPCEncoding.RankDirectory
import QLDPCEncoding.EvaluationSpace
import QLDPCEncoding.TailSolver

namespace QLDPCEncoding.TailProjection
open AdditiveFFT WireOrder
variable {I J G : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  (E : Finset (Finset I)) {m L p k : ℕ} {D : ℝ} (order : Fin m ≃ I)
  (hm : 1 ≤ m) (hl : L = Nat.clog 2 (m+2)) (hk : D = (m:ℝ)/2-k)
  (hd : 128*Real.sqrt m*L ≤ D)

include hm hl hk hd in
theorem coordinate_light (plan : TailPlan E k)
    {a : EvalTree.AdderImage E (Finset I)} (ha : coordinateLayers E order plan = some a) :
    a.1.order.Light m (forestRate m m m+46) := by
  cases plan with
  | low hc he =>
    change forwardLayers order E he = some a at ha
    have hz := congrArg (Option.map fun p : EvalTree.AdderImage E (Finset I) =>
      (⟨p.1,p.2,BorrowedReadout.transposeRows (supportOrder order E)
        (WireOrder.masks order).toVisitOrder p.2⟩ : EvaluationLayers E)) ha
    exact (evaluationSpace order E he hm hl hk hd hz).2
  | high hc he =>
    cases ha
    let b := WireOrder.raw (dualOrder E (supportOrder order E)) inferInstance
      ((WireTag.masks order).restrict (fun s => s ∈ dual E))
    have hb : b.Light m 1 := lightRaw (congrArg (1+·) b.scan_length)
    exact (hb.append (hb.append lightEmpty)).mono (by omega)

variable [Nonempty J] (jo : Fin (Fintype.card J) ≃ J)
    (x : J → J → Bits (Finset I)) (hp : channels J I ≤ 2^p)

theorem middle_visits (plan : TailPlan E k) :
    let b := (middleLayers E order jo x hp plan).1.order
    b.visits ≤ 300*(1+channels J I+2^m+Fintype.card J+b.size) := by
  have hc : Fintype.card I = m := (Fintype.card_congr order.symm).trans (Fintype.card_fin _)
  cases plan with
  | low _ _ =>
    have h : E.card ≤ 2^m := by simpa [hc] using Finset.card_le_univ E
    exact (rank_visits E (supportOrder order E) jo p).trans (by
      simp only [middleLayers,Bank.ordered]; omega)
  | high _ _ =>
    have h : (dual E).card ≤ 2^m := by simpa [hc] using Finset.card_le_univ (dual E)
    exact (high_visits E (supportOrder order E) jo p).trans
      (Nat.mul_le_mul_left _ (by simp only [middleLayers,Bank.ordered]; omega))

set_option synthInstance.maxSize 8192
set_option maxHeartbeats 900000 in
include hm hl hk hd in
theorem tail_layers_visits [CommGroup G] [Fintype G] [DecidableEq G]
    (e : Finset I ≃ G) (plan : TailPlan E k) {y : TailImage (J × G)}
    (h : tailLayers E e order jo x hp plan = some y) :
    y.1.order.visits ≤ (2*forestRate m m m+1000)*
      (1+channels J I+2^m+Fintype.card J+y.1.order.size) := by
  unfold tailLayers at h
  obtain ⟨a,ha,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨c,hc,h⟩ := Option.bind_eq_some_iff.mp h
  let b := (middleLayers E order jo x hp plan).1
  let o := supportOrder order E
  let t := (tailBank E o jo order a.1 b c.1).order
  have ht : y.1 = tailBank E o jo order a.1 b c.1 :=
    congrArg Sigma.fst (Option.some.inj h).symm
  rw [ht]
  have hj : 0 < (numbered jo).size := by rw [size,length]; exact Fintype.card_pos
  have hs : a.1.order.size ≤ t.size ∧ b.order.size ≤ t.size ∧ c.1.order.size ≤ t.size := by
    have hl' := Nat.le_mul_of_pos_left (c.1.order.size) hj
    have hr' := Nat.le_mul_of_pos_left ((masks order).size+((WireOrder.labels o).size+
      a.1.order.size)) hj
    simp only [t,tailBank,Bank.ordered,append_size,pairs_size]
    omega
  have hv := tail_visits E o jo order a.1 b c.1
  have hu := coordinate_light E order hm hl hk hd plan ha
  have hw := coordinate_light (dual E) order hm hl hk hd plan.other hc
  have hb : b.order.visits ≤ 300*(1+channels J I+2^m+Fintype.card J+b.order.size) :=
    middle_visits E order jo x hp plan
  have hi : Fintype.card I = m := (Fintype.card_congr order.symm).trans (Fintype.card_fin _)
  have he : E.card ≤ 2^m := by simpa [hi] using Finset.card_le_univ E
  let z := 1+channels J I+2^m+Fintype.card J+t.size
  have hu' := hu.trans (Nat.mul_le_mul_left _ (show 1+2^m+a.1.order.size ≤ z by unfold z;omega))
  have hw' := hw.trans (Nat.mul_le_mul_left _ (show 1+2^m+c.1.order.size ≤ z by unfold z;omega))
  apply hv.trans
  change _ ≤ (2*forestRate m m m+1000)*z
  simp only [add_mul,mul_assoc] at hu' hw' ⊢
  unfold z at hu' hw' ⊢
  unfold t at hu' hw' hs ⊢
  omega

end QLDPCEncoding.TailProjection
