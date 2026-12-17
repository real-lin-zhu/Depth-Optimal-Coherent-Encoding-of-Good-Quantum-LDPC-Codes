import QLDPCEncoding.BinaryLabels
import QLDPCEncoding.MaskWords
import QLDPCEncoding.WireDirectory

namespace QLDPCEncoding.AdditiveFFT
open BinaryAddress TailEvaluation WireOrder

/-- A wire name is supplied as primitive mask and ordinal fields. Layout
spans and family strides are shared with the numeric directory. -/
structure ScratchWords {X : Type} (x : WireOrder X) (c : ℕ) where
  run : ℕ → X → Counted (List Bool)
  spec : ∀ w, x.tag.bound ≤ 2^w → ∀ i,
    (run w i).value = digits w (x.code i) ∧ (run w i).work ≤ c*(1+w)^2

namespace ScratchWords
variable {X Y K : Type} {T : K → Type} {x : WireOrder X} {y : WireOrder Y}
    {c d : ℕ}

def widen (a : ScratchWords x c) (h : c ≤ d) : ScratchWords x d :=
  ⟨a.run,fun w hw i => ⟨(a.spec w hw i).1,(a.spec w hw i).2.trans (Nat.mul_le_mul_right _ h)⟩⟩

def empty : ScratchWords WireOrder.empty c :=
  ⟨fun _ i => Empty.elim i,fun _ _ i => Empty.elim i⟩

def mask {n : ℕ} [Fintype X] [DecidableEq X] (e : Fin n ≃ X) : ScratchWords (masks e) 3 :=
  ⟨fun w i => extendMask e w i,fun _ hw i =>
    extendMask_spec e ((Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hw) i⟩

def maskPair {n p : ℕ} [Fintype X] [DecidableEq X] (e : Fin n ≃ X) (v : Fin p ≃ Y) :
    ScratchWords ((masks e).pairs (numbered v)) 13 where
  run w i :=
    let z := extendMask e w i.1
    let y := BinaryAddress.combine w (digits w p) z.value (digits w (v.symm i.2).val)
    ⟨y.value,z.work+y.work+2*w⟩
  spec w hw i := by
    have hi : (masks e).code i.1 < 2^w := ((masks e).tag.encode i.1).isLt.trans_le
      ((Nat.le_mul_of_pos_right _ (Nat.zero_lt_of_lt (v.symm i.2).isLt)).trans hw)
    have hm : n ≤ w := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
      ((Nat.le_mul_of_pos_right _ (Nat.zero_lt_of_lt (v.symm i.2).isLt)).trans hw)
    obtain ⟨ha,hc⟩ := (mask e).spec w (Nat.pow_le_pow_right (by decide) hm) i.1
    obtain ⟨he,hb⟩ := LabelQuery.affine_spec w (v.symm i.2).val p _ hi
    dsimp only [mask,LabelQuery.affine] at ha hc he hb
    dsimp only
    rw [ha]
    exact ⟨he,by omega⟩

def append (a : ScratchWords x c) (b : ScratchWords y d) :
    ScratchWords (x.append y) (max c (d+4)) where
  run w i := match i with
    | .inl j => a.run w j
    | .inr j =>
      let z := b.run w j
      let r := plus (digits w x.tag.bound) z.value false
      ⟨r.value,z.work+r.work+w⟩
  spec w hw i := by
    change x.tag.bound+y.tag.bound ≤ 2^w at hw
    cases i with
    | inl j =>
      obtain ⟨he,hb⟩ := a.spec w (by omega) j
      exact ⟨he,hb.trans (Nat.mul_le_mul_right _ (le_max_left _ _))⟩
    | inr j =>
      obtain ⟨he,hb⟩ := b.spec w (by omega) j
      obtain ⟨hv,hc⟩ := plus_spec w x.tag.bound (y.code j) false
      simp only [Bool.toNat_false,add_zero] at hv
      dsimp only
      rw [he]
      refine ⟨hv,?_⟩
      apply le_trans _ (Nat.mul_le_mul_right _ (le_max_right _ _))
      rw [hc,add_mul]
      nlinarith [Nat.mul_le_mul_left w (show 1 ≤ w+1 by omega), show w ≤ w^2 by cases w <;> nlinarith]

def family [DecidableEq K] (o : WireOrder K) {f : ∀ i, WireOrder (T i)}
    (a : ∀ i, ScratchWords (f i) c) : ScratchWords (WireOrder.family o f) (c+10) :=
  let b := (o.items.map fun i => (f i).tag.bound).foldr max 0
  ⟨fun w x =>
    let z := (a x.1).run w x.2
    let r := BinaryAddress.combine w (digits w b) (digits w (o.code x.1)) z.value
    ⟨r.value,z.work+r.work+2*w⟩,by
    rintro w hw ⟨i,x⟩
    change o.tag.bound*b ≤ 2^w at hw
    have hl : (f i).tag.bound ≤ b := WireTag.leMax (List.mem_map.mpr ⟨i,o.all i,rfl⟩)
    have hx := ((f i).tag.encode x).isLt
    have hi := (o.tag.encode i).isLt
    have ho : o.code i < 2^w := hi.trans_le ((Nat.le_mul_of_pos_right _ (by omega : 0 < b)).trans hw)
    obtain ⟨he,hc⟩ := (a i).spec w (hl.trans ((Nat.le_mul_of_pos_left _ (by omega)).trans hw)) x
    obtain ⟨ha,hb⟩ := LabelQuery.affine_spec w ((f i).code x) b _ ho
    dsimp only [LabelQuery.affine] at ha hb
    dsimp only
    rw [he]
    exact ⟨ha,by rw [add_mul]; omega⟩⟩

end ScratchWords
end QLDPCEncoding.AdditiveFFT
