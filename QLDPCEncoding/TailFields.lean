import QLDPCEncoding.QueryFields
import QLDPCEncoding.CoordinateWords

namespace QLDPCEncoding.TailProjection
open AdditiveFFT LabelQuery DegreeCorrection TailEvaluation BinaryAddress
variable {I J G : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    (E : Finset (Finset I)) (jo : Fin (Fintype.card J) ≃ J)
    {m k : ℕ} (order : Fin m ≃ I) (plan : TailPlan E k) (xs : VisitOrder E)

set_option synthInstance.maxSize 8192

def rankFields (p : ℕ) : Fields (rankQuery E xs jo p) 48 :=
  let r := WireOrder.numbered (channelOrder jo I)
  let w := Fields.rowWith xs (ScratchWords.channel jo I)
  let z := w.append (Fields.void xs r)
  let b := Fields.block xs (ScratchWords.binaryChannels jo I p)
  ((w.append (Fields.empty xs)).append z).append ((w.append b).append z)

def highFields (p : ℕ) : Fields (highQuery E xs jo p) 56 :=
  let u := dualOrder E xs
  let w := Fields.row u (WireOrder.numbered jo)
  let a := w.append (w.append (rankFields _ jo u p))
  ⟨a.run,a.spec⟩

def middleFields (d : ℕ) : Fields (middleScratch E jo plan xs d) 56 :=
  match plan with
  | .low _ _ =>
    let z := rankFields E jo xs d
    ⟨z.run,fun w hw i => ⟨(z.spec w hw i).1,
      (z.spec w hw i).2.trans (Nat.mul_le_mul_right _ (by decide))⟩⟩
  | .high _ _ => highFields E jo xs d

def scratchFields (d : ℕ) (a c : Bank)
    (ha : ScratchWords a.order (72+18*m)) (hc : ScratchWords c.order (72+18*m)) :
    Fields (scratchQuery E jo order plan xs d a c) (101+18*m) :=
  let j := WireOrder.numbered jo
  let t := (Fields.row xs j).pad
  let z := Fields.duplicate j ((Fields.directWith xs (ScratchWords.mask order)).append
    ((Fields.ordinal xs).pad.append (Fields.directWith xs ha)))
  (t.append (z.append (t.append ((middleFields E jo plan xs d).pad.append
    (Fields.duplicate j (Fields.directWith xs hc)))))).widen (by omega)

variable [DecidableEq G] (e : Finset I ≃ G)

def inputFields : Fields (inputQuery E jo order e xs) 14 where
  run w i :=
    let z := extendMask order w (e.symm i.2)
    let t := BinaryAddress.combine w (digits w (2^m)) (digits w (jo.symm i.1).val) z.value
    ⟨(t.value,digits w 0),t.work+z.work+3*w⟩
  spec w hw i := by
    have hl := (kernel_ordinals jo order e).length
    change (kernelLabels jo order e).items.length ≤ 2^w at hw
    rw [hl] at hw
    have hi := (jo.symm i.1).isLt.trans_le
      ((Nat.le_mul_of_pos_right _ Nat.one_le_two_pow).trans hw)
    obtain ⟨hv,hb⟩ := affine_spec w (maskNumber order (e.symm i.2)) (2^m) _ hi
    have hm : m ≤ w := Nat.pow_le_pow_iff_right (by decide : 1 < 2) |>.mp
      ((Nat.le_mul_of_pos_left _ (Nat.zero_lt_of_lt (jo.symm i.1).isLt)).trans hw)
    obtain ⟨he,hc⟩ := extendMask_spec order hm (e.symm i.2)
    dsimp only [affine] at hv hb
    dsimp only
    rw [he]
    exact ⟨congrArg (fun z => (z,digits w 0)) hv,by nlinarith⟩

def tailFields (d : ℕ) (a c : Bank)
    (ha : ScratchWords a.order (72+18*m)) (hc : ScratchWords c.order (72+18*m)) :
    Fields (tailQuery E jo order plan e xs d a c) (110+20*m) :=
  let r := inputFields E jo order xs e
  (r.append (r.append (scratchFields E jo order plan xs d a c ha hc))).widen (by omega)

end QLDPCEncoding.TailProjection
