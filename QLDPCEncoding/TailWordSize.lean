import QLDPCEncoding.RoutingSpace
import QLDPCEncoding.KernelTailPass
import QLDPCEncoding.TailScaling
import QLDPCEncoding.BinaryLabels

namespace QLDPCEncoding.TailProjection
open AdditiveFFT TailEvaluation FastLine WireOrder
variable {I J G : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    [CommGroup G] [Fintype G] [DecidableEq G] {m k p : ℕ}
    (E : Finset (Finset I)) (order : Fin m ≃ I) (jo : Fin (Fintype.card J) ≃ J)
    (x : J → J → Bits (Finset I)) (hp : channels J I ≤ 2^p) (plan : TailPlan E k)

set_option synthInstance.maxSize 8192 in
theorem middle_width :
    (middleLayers E order jo x hp plan).1.order.size ≤
      2*(Fintype.card J*E.card) + rankSpace (channels J I) p*E.card := by
  cases plan with
  | low hc _ =>
    obtain ⟨_,_,_,hw,_⟩ := productRows_spec E hc (cardOrder order) (supportOrder order E) jo x hp
    exact ((rankOrder E (supportOrder order E) jo p).length.trans hw).le.trans (Nat.le_add_left _ _)
  | high hc _ =>
    obtain ⟨_,_,_,hw,_⟩ := productRows_spec (dual E) hc (cardOrder order)
      (supportOrder order (dual E)) jo x hp
    have he : (dual E).card = E.card := by simpa using Fintype.card_congr (flip E)
    apply (highOrder E (supportOrder order E) jo p).length.le.trans
    simp only [HighWork,BorrowedReadout.Bank,AdditionWires,Fintype.card_sum,Fintype.card_prod,
      Fintype.card_coe,hw,he]
    omega

variable (e : Finset I ≃ G)
    (hm : 2 ≤ m) (hd : 128*Real.sqrt m*Nat.clog 2 (m+2) ≤ (m:ℝ)/2-k)
    (hj : 1 ≤ Fintype.card J) (hu : Fintype.card J ≤ m^2)
    (he : p = Nat.clog 2 (Fintype.card J*(m+1)))

omit [CommGroup G] [Fintype G] in
include hm hd hj hu he in
set_option maxHeartbeats 800000 in
theorem endpoint_size {y : TailImage (J × G)} (hy : tailLayers E e order jo x hp plan = some y) :
    (endpointOrder jo order e y.1).size ≤ 2^(11*m+7) := by
  have hi : Fintype.card I = m := (Fintype.card_congr order.symm).trans (Fintype.card_fin _)
  obtain ⟨A,U,ha,_,_,ea⟩ := coordinate E order hi (by omega) rfl rfl hd plan
  obtain ⟨C,V,hc,_,_,ec⟩ := coordinate (dual E) order hi (by omega) rfl rfl hd plan.other
  have hb := middle_width E order jo x hp plan
  have hn : E.card ≤ 2^m := by simpa [hi] using Finset.card_le_univ E
  have hr : rankSpace (channels J I) p ≤ 40*m^10 := by
    rw [he,channels,hi]
    exact (rankBounds hm hj hu).2.1
  have ht : Fintype.card J ≤ (2^m)^10 :=
    hu.trans ((Nat.pow_le_pow_right (by omega) (by decide : 2 ≤ 10)).trans
      (Nat.pow_le_pow_left (Nat.lt_two_pow_self.le) _))
  have hw : rankSpace (channels J I) p ≤ 40*(2^m)^10 :=
    hr.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left Nat.lt_two_pow_self.le _))
  have hk : (WireOrder.labels (kernelLabels jo order e)).size = Fintype.card J*2^m :=
    (kernel_ordinals jo order e).length
  have hs : (WireOrder.labels (supportOrder order E)).size = E.card :=
    (WireOrder.labels _).length.trans (Fintype.card_coe _)
  have hj' : (WireOrder.numbered jo).size = Fintype.card J := (numbered jo).length
  have ha' : A.order.size ≤ 14*2^m := A.order.length.trans_le ha
  have hc' : C.order.size ≤ 14*2^m := C.order.length.trans_le hc
  unfold tailLayers at hy
  rw [ea,ec] at hy
  cases hy
  simp only [endpointOrder,tailBank,Bank.ordered,append_size,pairs_size,hk,hs,hj',
    (masks_cost order).2]
  have hb' := hb.trans (Nat.add_le_add (Nat.mul_le_mul_left 2 (Nat.mul_le_mul ht hn))
    (Nat.mul_le_mul hw hn))
  let b := (2^m)^10
  apply le_trans (b := b*2^m+(b*2^m+(b*2^m+(b*(2^m+(2^m+14*2^m))+
    (b*2^m+((2*(b*2^m)+40*b*2^m)+b*(14*2^m)))))))
  · gcongr
  · rw [show 11*m+7 = m*10+m+7 by omega,pow_add,pow_add,pow_mul]
    unfold b
    ring_nf
    omega

include hm hd hj hu he in
theorem endpoint_width {y : TailImage (J × G)} (hy : tailLayers E e order jo x hp plan = some y) :
    (endpointOrder jo order e y.1).tag.bound ≤ 2^passWidth m y.2.flatten.length := by
  have hs := endpoint_size E order jo x hp plan e hm hd hj hu he hy
  let _ : Nonempty J := Fintype.card_pos_iff.mp hj
  have h := tail_layers_space E order (by omega) rfl rfl hd jo x hp e plan hy
  have h₁ : 1 ≤ spaceFactor m := by change 0 < spaceFactor m; unfold spaceFactor forestFactor treeFactor; positivity
  have hr := (labels_fit (kernelLabels jo order e)).mono h₁
  have hf : (endpointOrder jo order e y.1).Fits (spaceFactor m) :=
    hr.append (hr.append h)
  apply Nat.le_trans hf
  apply (Nat.mul_le_mul (spaceFactor_le _) hs).trans
  rw [← pow_add]
  apply Nat.pow_le_pow_right (by decide)
  unfold passWidth
  omega

end QLDPCEncoding.TailProjection
