import QLDPCEncoding.ScratchWords
import QLDPCEncoding.TailOrder

namespace QLDPCEncoding.AdditiveFFT.ScratchWords
open TailProjection TailEvaluation BinaryAddress
variable {J X : Type} [Fintype J] (jo : Fin (Fintype.card J) ≃ J) (I : Type) [Fintype I]

def channel : ScratchWords (WireOrder.numbered (channelOrder jo I)) 10 where
  run w i := LabelQuery.affine w i.2.val (Fintype.card I+1) (jo.symm i.1).val
  spec w hw i := by
    change Fintype.card (J × Rank I) ≤ 2^w at hw
    rw [channelCard,channels] at hw
    exact LabelQuery.affine_spec w _ _ _ ((jo.symm i.1).isLt.trans_le
      ((Nat.le_mul_of_pos_right _ (Nat.succ_pos _)).trans hw))

def masked {x : WireOrder X} {c : ℕ} (a : ScratchWords x c) (p : ℕ) :
    ScratchWords (x.pairs (WireOrder.masks (Equiv.refl (Fin p)))) (c+13) where
  run w i :=
    let z := extendMask (Equiv.refl (Fin p)) w i.2
    let t := a.run w i.1
    let y := BinaryAddress.combine w (digits w (2^p)) t.value z.value
    ⟨y.value,t.work+z.work+y.work+w⟩
  spec w hw i := by
    change x.tag.bound * 2^p ≤ 2^w at hw
    have hx := (x.tag.encode i.1).isLt
    have hl := (Nat.le_mul_of_pos_right _ (by positivity : 0 < 2^p)).trans hw
    obtain ⟨ha,hb⟩ := a.spec w hl i.1
    obtain ⟨he,hc⟩ := (mask (Equiv.refl (Fin p))).spec w
      ((Nat.le_mul_of_pos_left _ (Nat.zero_lt_of_lt hx)).trans hw) i.2
    obtain ⟨hv,hd⟩ := LabelQuery.affine_spec w
      ((WireOrder.masks (Equiv.refl (Fin p))).code i.2) (2^p) (x.code i.1) (hx.trans_le hl)
    dsimp only [mask,LabelQuery.affine] at he hc hv hd
    dsimp only
    rw [ha,he]
    exact ⟨hv,by rw [add_mul]; omega⟩

def void (x : WireOrder X) : ScratchWords (x.pairs WireOrder.empty) 0 :=
  ⟨fun _ i => Empty.elim i.2,fun _ _ i => Empty.elim i.2⟩

def binaryChannels (p : ℕ) :
    ScratchWords (binaryOrder (WireOrder.numbered (channelOrder jo I)) p) 39 :=
  let r := channel jo I
  let w := r.masked p
  let v := void (WireOrder.numbered (channelOrder jo I))
  w.append (v.append (w.append ((empty (c := 0)).append (w.append (r.append v)))))

end QLDPCEncoding.AdditiveFFT.ScratchWords
