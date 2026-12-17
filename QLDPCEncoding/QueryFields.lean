import QLDPCEncoding.ChannelWords
import QLDPCEncoding.TailQuery

namespace QLDPCEncoding.AdditiveFFT.LabelQuery
open TailEvaluation BinaryAddress

variable {K X Y : Type} [DecidableEq K] {o : VisitOrder K}
    {x : WireOrder X} {y : WireOrder Y}

/-- From the primitive wire codes, compute the two arithmetic fields used
after support lookup. The support name itself is handled separately. -/
structure Fields (u : LabelQuery o x) (c : ℕ) where
  run : ℕ → X → Counted (List Bool × List Bool)
  spec : ∀ w, x.tag.bound ≤ 2^w → ∀ i,
    (run w i).value = (digits w (u.base i),digits w (u.stride i)) ∧
    (run w i).work ≤ c*(1+w)^2

namespace Fields
variable {u : LabelQuery o x} {v : LabelQuery o y} {c d : ℕ}

def row (o : VisitOrder K) (x : WireOrder X) : Fields (LabelQuery.row o x) 11 where
  run w i :=
    let t := affine w 0 o.items.length (x.code i.1)
    ⟨(t.value,digits w 1),t.work+w⟩
  spec w hw i := by
    have hp : 0 < o.items.length := List.length_pos_of_mem (o.all i.2)
    have hi : x.code i.1 < 2^w := (x.tag.encode i.1).isLt.trans_le
      ((Nat.le_mul_of_pos_right _ hp).trans hw)
    obtain ⟨he,hb⟩ := affine_spec w 0 o.items.length _ hi
    rw [zero_add] at he
    exact ⟨congrArg (fun z => (z,digits w 1)) he,by dsimp only; nlinarith⟩

private def raw (u : LabelQuery o x) : Fields u 2 where
  run w i := ⟨(digits w (u.base i),digits w (u.stride i)),2*w⟩
  spec w _ _ := ⟨rfl,by dsimp only; nlinarith⟩

def widen (a : Fields u c) (h : c ≤ d) : Fields u d :=
  ⟨a.run,fun w hw i => ⟨(a.spec w hw i).1,(a.spec w hw i).2.trans (Nat.mul_le_mul_right _ h)⟩⟩

def block (o : VisitOrder K) (a : ScratchWords x c) : Fields (LabelQuery.block o x) (c+1) where
  run w i :=
    let t := a.run w i.2
    ⟨(t.value,digits w x.tag.bound),t.work+w⟩
  spec w hw i := by
    have hl := WireTag.leMax (List.mem_map_of_mem (f := fun _ => x.tag.bound) (o.all i.1))
    obtain ⟨he,hb⟩ := a.spec w (hl.trans
      ((Nat.le_mul_of_pos_left _ (List.length_pos_of_mem (o.all i.1))).trans hw)) i.2
    exact ⟨congrArg (fun z => (z,digits w x.tag.bound)) he,by dsimp only; nlinarith⟩

def rowWith (o : VisitOrder K) (a : ScratchWords x c) : Fields (LabelQuery.row o x) (c+11) where
  run w i :=
    let z := a.run w i.1
    let t := BinaryAddress.combine w (digits w o.items.length) z.value (digits w 0)
    ⟨(t.value,digits w 1),z.work+t.work+3*w⟩
  spec w hw i := by
    have hl : x.tag.bound ≤ 2^w :=
      (Nat.le_mul_of_pos_right _ (List.length_pos_of_mem (o.all i.2))).trans hw
    obtain ⟨ha,hc⟩ := a.spec w hl i.1
    obtain ⟨he,hb⟩ := affine_spec w 0 o.items.length (x.code i.1) ((x.tag.encode i.1).isLt.trans_le hl)
    rw [zero_add] at he
    dsimp only [affine] at he hb
    dsimp only
    rw [ha]
    exact ⟨congrArg (fun z => (z,digits w 1)) he,by rw [add_mul]; omega⟩

def directWith (o : VisitOrder K) (a : ScratchWords x c) : Fields (LabelQuery.direct o x) (c+1) where
  run w i := ⟨((a.run w i).value,digits w 0),(a.run w i).work+w⟩
  spec w hw i := by
    obtain ⟨ha,hc⟩ := a.spec w hw i
    exact ⟨congrArg (fun z => (z,digits w 0)) ha,by dsimp only; nlinarith⟩

def empty (o : VisitOrder K) : Fields (LabelQuery.empty o) 2 := raw _

def void (o : VisitOrder K) (x : WireOrder X) : Fields (LabelQuery.void o x) 2 := raw _

def ordinal (o : VisitOrder K) : Fields (LabelQuery.ordinal o) 2 := raw _

def pad (z : Fields u c) : Fields u.pad c := ⟨z.run,z.spec⟩

def append (a : Fields u c) (b : Fields v d) : Fields (u.append v) (max c (d+4)) where
  run w i := match i with
    | .inl j => a.run w j
    | .inr j =>
      let z := b.run w j
      let r := plus (digits w x.tag.bound) z.value.1 false
      ⟨(r.value,z.value.2),z.work+r.work+w⟩
  spec w hw i := by
    change x.tag.bound+y.tag.bound ≤ 2^w at hw
    cases i with
    | inl j =>
      obtain ⟨he,hb⟩ := a.spec w (by omega) j
      exact ⟨he,hb.trans (Nat.mul_le_mul_right _ (le_max_left _ _))⟩
    | inr j =>
      obtain ⟨he,hb⟩ := b.spec w (by omega) j
      obtain ⟨hv,hc⟩ := plus_spec w x.tag.bound (v.base j) false
      simp only [Bool.toNat_false,add_zero] at hv
      dsimp only
      rw [he]
      refine ⟨congrArg (fun z => (z,digits w (v.stride j))) hv,?_⟩
      apply le_trans _ (Nat.mul_le_mul_right _ (le_max_right _ _))
      dsimp only
      rw [hc,add_mul]
      nlinarith [show w ≤ w^2 by cases w <;> nlinarith]

def duplicate (x : WireOrder X) (b : Fields v d) :
    Fields (LabelQuery.duplicate x v) (d+12) where
  run w i :=
    let t := b.run w i.2
    let z := BinaryAddress.combine w (digits w y.tag.bound) (digits w (x.code i.1)) t.value.1
    ⟨(z.value,t.value.2),t.work+z.work+2*w⟩
  spec w hw i := by
    change x.tag.bound*y.tag.bound ≤ 2^w at hw
    have hx := (x.tag.encode i.1).isLt
    have hy := (y.tag.encode i.2).isLt
    obtain ⟨he,hb⟩ := b.spec w ((Nat.le_mul_of_pos_left _ (Nat.zero_lt_of_lt hx)).trans hw) i.2
    have hi : x.code i.1 < 2^w := hx.trans_le
      ((Nat.le_mul_of_pos_right _ (Nat.zero_lt_of_lt hy)).trans hw)
    obtain ⟨ha,hc⟩ := affine_spec w (v.base i.2) y.tag.bound _ hi
    rw [add_comm (v.base _)] at ha
    dsimp only
    rw [he]
    refine ⟨congrArg (fun z => (z,digits w (v.stride i.2))) ha,?_⟩
    dsimp only [affine] at hc
    dsimp only
    rw [add_mul]
    nlinarith

end Fields
end QLDPCEncoding.AdditiveFFT.LabelQuery
