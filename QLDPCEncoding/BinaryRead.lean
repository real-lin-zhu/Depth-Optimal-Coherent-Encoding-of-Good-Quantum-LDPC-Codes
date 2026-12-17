import QLDPCEncoding.GroupDigits

namespace QLDPCEncoding.BinaryAddress
open TailEvaluation

def same : List Bool → List Bool → Counted Bool
  | [],[] => ⟨true,1⟩
  | x::xs,y::ys =>
    let t := same xs ys
    ⟨(x == y) && t.value,4+t.work⟩
  | _,_ => ⟨false,1⟩

theorem same_spec (w x y : ℕ) (hx : x < 2^w) (hy : y < 2^w) :
    let t := same (digits w x) (digits w y)
    t.value = decide (x = y) ∧ t.work = 4*w+1 := by
  induction w generalizing x y with
  | zero =>
    rw [pow_zero] at hx hy
    have : x = y := by omega
    subst y
    simp [same,digits]
  | succ w ih =>
    rw [pow_succ] at hx hy
    obtain ⟨he,hw⟩ := ih (x/2) (y/2) (by omega) (by omega)
    simp only [digits,same,he,hw]
    constructor
    · apply Bool.eq_iff_iff.mpr
      simp only [Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq,decide_eq_decide]
      omega
    · omega

variable {X : Type}

/-- Sequential read with a low-bit-first address counter. The caller
accounts separately for the payload width of each visited record. -/
def seek (key : List Bool) : List Bool → List X → Counted (Option X)
  | _,[] => ⟨none,1⟩
  | counter,x::xs =>
    let t := same counter key
    if t.value then ⟨some x,t.work+2⟩
    else
      let c := increment counter
      let r := seek key c.value xs
      ⟨r.value,t.work+2+c.work+r.work⟩

theorem seek_spec (w start : ℕ) (l : List X) (i : ℕ) (hi : i < l.length)
    (hw : start+l.length ≤ 2^w) :
    let t := seek (digits w (start+i)) (digits w start) l
    t.value = some l[i] ∧ t.work ≤ 1+l.length*(6*w+6) := by
  induction l generalizing start i with
  | nil => simp at hi
  | cons x xs ih =>
    rw [List.length_cons] at hw hi
    obtain ⟨he,hb⟩ := same_spec w start (start+i) (by omega) (by omega)
    simp only [seek,he,hb,List.length_cons,Nat.succ_mul xs.length]
    cases i with
    | zero =>
      simp only [Nat.add_zero,decide_true,↓reduceIte,List.getElem_cons_zero]
      exact ⟨trivial,by omega⟩
    | succ i =>
      obtain ⟨ec,bc⟩ := increment_spec w start
      obtain ⟨er,br⟩ := ih (start+1) i (by omega) (by omega)
      rw [if_neg (by simp),ec,show start+i.succ = start+1+i by omega]
      exact ⟨er,by dsimp only; omega⟩

def readAt (w : ℕ) (key : List Bool) (l : List X) : Counted (Option X) :=
  let z := seek key (digits w 0) l
  ⟨z.value,w+z.work⟩

theorem readAt_spec (w : ℕ) (l : List X) (i : ℕ) (hi : i < l.length) (hw : l.length ≤ 2^w) :
    let t := readAt w (digits w i) l
    t.value = some l[i] ∧ t.work ≤ w+1+l.length*(6*w+6) := by
  have h := seek_spec w 0 l i hi (by omega)
  simp only [Nat.zero_add] at h
  exact ⟨h.1,(Nat.add_le_add_left h.2 w).trans_eq (Nat.add_assoc _ _ _).symm⟩

def vectorRead {n : ℕ} (w : ℕ) (key : List Bool) (v : Vector X n) (payload : ℕ) :=
  let z := readAt w key v.toList
  (⟨z.value,z.work+n*payload⟩ : Counted (Option X))

def readBudget (n w p : ℕ) := w+1+n*(6*w+6)+n*p

theorem vectorRead_spec {n : ℕ} (w : ℕ) (v : Vector X n) (payload : ℕ) (i : Fin n)
    (hw : n ≤ 2^w) :
    let z := vectorRead w (digits w i.val) v payload
    z.value = some v[i.val] ∧ z.work ≤ readBudget n w payload := by
  have h := readAt_spec w v.toList i.val (by simp) (by simpa)
  simp only [Vector.getElem_toList,Vector.length_toList] at h
  exact ⟨h.1,Nat.add_le_add_right h.2 _⟩

end QLDPCEncoding.BinaryAddress

namespace QLDPCEncoding.AddressLevel.GroupDigits
open BinaryAddress
attribute [local instance] AddressLevel.eqX
variable {I : Type} {B : AddressLevel I} {h : ℕ} (G : GroupDigits B h)

def compareBits (w : ℕ) (x y : B.X) : Counted Bool := do
  let a ← G.read w x
  let b ← G.read w y
  same a b

theorem compareBits_spec (w : ℕ) (hw : B.n ≤ 2^w) (x y : B.X) :
    let t := G.compareBits w x y
    t.value = decide (x = y) ∧ t.work ≤ 2*digitBudget h w+(4*w+1) := by
  obtain ⟨hx,bx⟩ := G.spec w hw x
  obtain ⟨hy,by'⟩ := G.spec w hw y
  obtain ⟨he,hb⟩ := same_spec w _ _ ((B.order.symm x).isLt.trans_le hw)
    ((B.order.symm y).isLt.trans_le hw)
  simp only [compareBits,Counted.bind_value,Counted.bind_work,hx,hy,he,hb]
  constructor
  · simp [Fin.val_inj]
  · omega

end QLDPCEncoding.AddressLevel.GroupDigits
