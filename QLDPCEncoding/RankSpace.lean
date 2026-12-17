import QLDPCEncoding.TailDirectory

namespace QLDPCEncoding.AdditiveFFT.WireOrder
variable {X Y : Type} {b : ℕ}

theorem labels_fit [DecidableEq X] (o : VisitOrder X) : (labels o).Fits 1 := by
  unfold Fits
  rw [one_mul]
  exact le_rfl

theorem Fits.product {x : WireOrder X} {y : WireOrder Y} (hx : x.Fits 1) (hy : y.Fits b) :
    (x.pairs y).Fits b := by
  unfold Fits at *
  rw [one_mul] at hx
  change x.tag.bound*y.tag.bound ≤ b*(x.pairs y).size
  rw [pairs_size, mul_left_comm b]
  exact Nat.mul_le_mul hx hy

end QLDPCEncoding.AdditiveFFT.WireOrder

namespace QLDPCEncoding.TailProjection
open AdditiveFFT WireOrder

theorem binary_fits {R : Type} (r : WireOrder R) (p : ℕ) (hr : r.Fits 1) :
    (binaryOrder r p).Fits 1 := by
  have w := hr.product (denseMasks (Equiv.refl (Fin p)))
  have v := hr.product (fitsEmpty (b := 1))
  exact w.append (v.append (w.append (fitsEmpty.append (w.append (hr.append v)))))

variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    (E : Finset (Finset I)) (o : VisitOrder E) (jo : Fin (Fintype.card J) ≃ J) (p : ℕ)

theorem rank_fits : (rankOrder E o jo p).Fits (2^Fintype.card I) := by
  have hr := denseNumbered (channelOrder jo I)
  have hw := (hr.product (labels_fit o)).mono (show 1 ≤ 2^Fintype.card I from Nat.one_le_two_pow)
  have hz := hw.append ((hr.product (fitsEmpty (b := 1))).mono Nat.one_le_two_pow)
  have hb : (WireOrder.labels o).tag.bound * 1 ≤ 2^Fintype.card I := by
    rw [mul_one]
    change (WireOrder.labels o).items.length ≤ _
    rw [length,Fintype.card_coe]
    simpa using Finset.card_le_univ E
  have hf := (fitsFamily (WireOrder.labels o)
    (fun _ => binaryOrder (numbered (channelOrder jo I)) p)
    (fun _ => binary_fits _ p hr)).mono hb
  exact ((hw.append fitsEmpty).append hz).append ((hw.append hf).append hz)

theorem high_fits : (highOrder E o jo p).Fits (2^Fintype.card I) := by
  have hw := ((denseNumbered jo).product (labels_fit (dualOrder E o))).mono
    (show 1 ≤ 2^Fintype.card I from Nat.one_le_two_pow)
  exact hw.append (hw.append (rank_fits _ (dualOrder E o) jo p))

end QLDPCEncoding.TailProjection
