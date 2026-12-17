import QLDPCEncoding.SubsetAddresses

namespace QLDPCEncoding.TailEvaluation

/-- A binary address selects a path, least significant bit first.
A missing branch denotes a block of zeros. -/
inductive BitStore where
  | zero
  | leaf (bit : Bit)
  | fork (lo hi : BitStore)

namespace BitStore

def child : BitStore → Bool → BitStore
  | .fork a b, k => if k then b else a
  | _, _ => .zero

def root : BitStore → Bit
  | .leaf x => x
  | _ => 0

def read (t : BitStore) : List Bool → Counted Bit
  | [] => ⟨t.root,1⟩
  | k::ks =>
    let z := read (t.child k) ks
    ⟨z.value,1+z.work⟩

def put (t : BitStore) (x : Bit) : List Bool → Counted BitStore
  | [] => ⟨.leaf x,1⟩
  | k::ks =>
    let z := put (t.child k) x ks
    let u := if k then fork (t.child false) z.value else fork z.value (t.child true)
    ⟨u,2+z.work⟩

theorem read_work (t : BitStore) (ks : List Bool) :
    (t.read ks).work = ks.length+1 := by
  induction ks generalizing t with
  | nil => rfl
  | cons k ks ih => simp only [read,ih,List.length_cons]; omega

theorem put_work (t : BitStore) (x : Bit) (ks : List Bool) :
    (t.put x ks).work = 2*ks.length+1 := by
  induction ks generalizing t with
  | nil => rfl
  | cons k ks ih => simp only [put,ih,List.length_cons]; omega

theorem read_put (t : BitStore) (x : Bit) (ks js : List Bool) (hl : ks.length = js.length) :
    ((t.put x ks).value.read js).value = if ks = js then x else (t.read js).value := by
  induction ks generalizing t js with
  | nil =>
    cases js with
    | nil => rfl
    | cons => simp at hl
  | cons k ks ih =>
    cases js with
    | nil => simp at hl
    | cons j js =>
      have h := ih (t.child k) js (by simpa using hl)
      cases k <;> cases j <;> simp [put,read,child,h] at h ⊢

theorem width (w i : ℕ) : (digits w i).length = w := by
  induction w generalizing i <;> simp_all [digits]

def get (t : BitStore) (w i : ℕ) := (t.read (digits w i)).value

theorem get_put (t : BitStore) (x : Bit) {w i j : ℕ} (hi : i < 2^w) (hj : j < 2^w) :
    (t.put x (digits w i)).value.get w j = if i = j then x else t.get w j := by
  unfold get
  rw [read_put _ _ _ _ (by simp [width])]
  have he : digits w i = digits w j ↔ i = j := by
    induction w generalizing i j with
    | zero =>
      rw [pow_zero] at hi hj
      simp [show i = j by omega]
    | succ w ih =>
      rw [pow_succ] at hi hj
      have h := ih (i := i/2) (j := j/2) (by omega) (by omega)
      simp only [digits,List.cons.injEq,decide_eq_decide,h]
      omega
  simp only [he]

/-- Insert a consecutive block of bits. -/
def load (w start : ℕ) : List Bit → Counted BitStore
  | [] => ⟨zero,1⟩
  | x::xs =>
    let t := load w (start+1) xs
    let u := t.value.put x (digits w start)
    ⟨u.value,t.work+(2*w+2)+u.work⟩

theorem load_work (w start : ℕ) (xs : List Bit) :
    (load w start xs).work = 1+xs.length*(4*w+3) := by
  induction xs generalizing start with
  | nil => simp [load]
  | cons x xs ih =>
    simp only [load,ih,put_work,width,List.length_cons,Nat.succ_mul]
    omega

theorem load_get (w start : ℕ) (xs : List Bit) (hw : start+xs.length ≤ 2^w)
    (i : ℕ) (hi : i < xs.length) :
    (load w start xs).value.get w (start+i) = xs[i] := by
  induction xs generalizing start i with
  | nil => simp at hi
  | cons x xs ih =>
    rw [List.length_cons] at hw hi
    rw [load]
    dsimp only
    rw [get_put _ _ (by omega) (by omega)]
    cases i with
    | zero => simp
    | succ i =>
      rw [if_neg (by omega),show start+i.succ = start+1+i by omega]
      exact ih _ (by omega) i (by omega)

def vector (t : BitStore) (w : ℕ) : Vector Bit (2^w) :=
  Vector.ofFn fun i => t.get w i.val

theorem vector_load (w : ℕ) (v : Vector Bit (2^w)) :
    (load w 0 v.toList).value.vector w = v := by
  apply Vector.ext
  intro i hi
  have h := load_get w 0 v.toList (by simp) i (by simpa)
  simpa [vector] using h

theorem vector_put (t : BitStore) (w i : ℕ) (hi : i < 2^w) (x : Bit) :
    (t.put x (digits w i)).value.vector w = (t.vector w).set i x := by
  apply Vector.ext
  intro j hj
  simp [vector,Vector.getElem_set,get_put _ _ hi hj]

end BitStore
end QLDPCEncoding.TailEvaluation
