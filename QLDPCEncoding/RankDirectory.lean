import QLDPCEncoding.TailOrder
import QLDPCEncoding.DirectoryJoin

namespace QLDPCEncoding.TailProjection
open AdditiveFFT WireOrder

theorem binary_visits {R : Type} (r : WireOrder R) (p : ℕ)
    (hr : r.visits = 1+r.size) (hp : 0 < r.size) :
    (binaryOrder r p).visits ≤ 128+128*(binaryOrder r p).size := by
  let q := masks (Equiv.refl (Fin p))
  have hm : q.size ≤ r.size*q.size := Nat.le_mul_of_pos_left _ hp
  have hc : q.visits = 1+q.size := (masks_cost _).1
  have he : WireOrder.empty.size = 0 := rfl
  have hv : WireOrder.empty.visits = 1 := rfl
  unfold binaryOrder
  simp only [append_visits,pairs_visits,append_size,pairs_size,hr,he,hv,Nat.mul_zero]
  unfold q at hm hc
  omega

variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    (E : Finset (Finset I)) (o : VisitOrder E) (jo : Fin (Fintype.card J) ≃ J) (p : ℕ)

theorem rank_visits [Nonempty J] :
    (rankOrder E o jo p).visits ≤
      256*(1+(channels J I)+E.card+(rankOrder E o jo p).size) := by
  let r := numbered (channelOrder jo I)
  let x := WireOrder.labels o
  have hr : r.visits = 1+r.size := (numbered_cost _).1
  have hw : r.size = channels J I := by
    rw [size,length,channelCard]
  have hp : 0 < r.size := by rw [size,length]; exact Fintype.card_pos
  have hx : x.visits = 1+x.size := by simp [x,visits,WireOrder.labels,KeyBlock.raw,size]
  have hy : x.size = E.card := x.length.trans (Fintype.card_coe _)
  have he : WireOrder.empty.size = 0 := rfl
  have hv : WireOrder.empty.visits = 1 := rfl
  have hb := family_bound x (fun _ => binaryOrder r p)
    (a := 128) (b := 128) (fun _ => binary_visits r p hr hp)
  unfold rankOrder
  simp only [append_visits,pairs_visits,append_size,pairs_size,he,hv,Nat.mul_zero]
  unfold x r at *
  omega

theorem high_visits [Nonempty J] :
    (highOrder E o jo p).visits ≤
      300*(1+channels J I+(dual E).card+Fintype.card J+(highOrder E o jo p).size) := by
  let x := dualOrder E o
  have hy : (WireOrder.labels x).size = (dual E).card :=
    (WireOrder.labels x).length.trans (Fintype.card_coe _)
  have hx : (WireOrder.labels x).visits = 1+(WireOrder.labels x).size := by
    simp [visits,WireOrder.labels,KeyBlock.raw,size]
  have h := rank_visits (dual E) x jo p
  obtain ⟨hv,hs⟩ := numbered_cost jo
  unfold highOrder
  simp only [append_visits,pairs_visits,append_size,pairs_size]
  unfold x at *
  omega

theorem tail_visits {m : ℕ} (v : Fin m ≃ I) (a b c : Bank) :
    let y := (tailBank E o jo v a b c).order
    y.visits ≤ a.order.visits+b.order.visits+c.order.visits+
      64*(1+Fintype.card J+2^m+E.card+a.order.size+c.order.size+y.size) := by
  have hy : (WireOrder.labels o).size = E.card :=
    (WireOrder.labels o).length.trans (Fintype.card_coe _)
  have hx : (WireOrder.labels o).visits = 1+(WireOrder.labels o).size := by
    simp [visits,WireOrder.labels,KeyBlock.raw,size]
  obtain ⟨hv,hs⟩ := numbered_cost jo
  obtain ⟨hm,hw⟩ := masks_cost v
  simp only [tailBank,Bank.ordered,append_visits,pairs_visits,append_size,pairs_size]
  omega

end QLDPCEncoding.TailProjection
