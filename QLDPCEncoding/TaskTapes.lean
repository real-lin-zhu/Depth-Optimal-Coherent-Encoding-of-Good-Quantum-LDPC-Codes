import QLDPCEncoding.DegreeCounters

namespace QLDPCEncoding.AdditiveFFT.TaskTape

/-- A run of marks followed by a delimiter. Only local task parameters
are stored this way. The register of length 2^m is never a parameter. -/
abbrev Tape := List Unit

def marks (n : ℕ) : Tape := List.replicate n ()

@[simp] theorem marks_length (n : ℕ) : (marks n).length = n := List.length_replicate

def cross (a b : Tape) : Tape := a.flatMap fun _ => b

@[simp] theorem cross_length (a b : Tape) : (cross a b).length = a.length*b.length := by
  simp only [cross,List.length_flatMap,List.map_const',List.sum_replicate_nat]

/-- Compare by walking along both runs. -/
def fits : Tape → Tape → Bool
  | [],_ => true
  | _::_,[] => false
  | _::a,_::b => fits a b

@[simp] theorem fits_spec (a b : Tape) : fits a b = true ↔ a.length ≤ b.length := by
  induction a generalizing b with
  | nil => simp [fits]
  | cons x xs ih => cases b <;> simp [fits,ih]

def strip : Tape → Tape → Tape
  | [],ys => ys
  | _::_,[] => []
  | _::xs,_::ys => strip xs ys

@[simp] theorem strip_length (a b : Tape) : (strip a b).length = b.length-a.length := by
  induction a generalizing b with
  | nil => simp [strip]
  | cons x xs ih => cases b <;> simp [strip,ih]

/-- Every iteration consumes a nonempty block. Empty divisors give zero. -/
def blocks (b : Tape) : Tape → Tape → Counted Tape
  | [],_ => ⟨[],1⟩
  | _::fuel,a =>
    if !b.isEmpty && fits b a then
      let r := blocks b fuel (strip b a)
      ⟨()::r.value,8*(b.length+1)+r.work⟩
    else ⟨[],8*(b.length+1)⟩

theorem blocks_spec (b f a : Tape) (h : a.length ≤ f.length) :
    (blocks b f a).value.length = a.length / b.length ∧
    (blocks b f a).work ≤ 1+f.length*(8*(b.length+1)) := by
  induction f generalizing a with
  | nil =>
    have hz : a.length = 0 := by simpa using h
    simp [blocks,hz]
  | cons x f ih =>
    rw [blocks,List.length_cons,Nat.succ_mul f.length]
    rw [List.length_cons] at h
    split
    next ok =>
      have hb : 0 < b.length ∧ b.length ≤ a.length := by
        simpa [List.isEmpty_iff, List.length_pos_iff] using ok
      obtain ⟨he,hw⟩ := ih (strip b a) (by rw [strip_length]; omega)
      rw [strip_length] at he
      dsimp only [List.length_cons]
      rw [he,Nat.div_eq_sub_div hb.1 hb.2]
      exact ⟨rfl,by omega⟩
    next no =>
      have hn : ¬(0 < b.length ∧ b.length ≤ a.length) := by
        simpa [List.isEmpty_iff,List.length_pos_iff] using no
      rw [Nat.div_eq,if_neg hn]
      exact ⟨rfl,by dsimp only; omega⟩

/-- Double the capacity until the variables fit. -/
def grow (u : Tape) : Tape → Tape → Tape → Counted (Tape × Tape)
  | [],s,b => ⟨(s,b),1⟩
  | _::f,s,b =>
    if fits u b then ⟨(s,b),4*(u.length+1)⟩
    else
      let t := grow u f (()::s) (b++b)
      ⟨t.value,8*(u.length+b.length+1)+t.work⟩

theorem grow_spec (u f s b : Tape) (hb : b.length = 2^s.length)
    (hs : s.length ≤ Nat.clog 2 u.length) (hf : Nat.clog 2 u.length ≤ s.length+f.length) :
    let t := grow u f s b
    t.value.1.length = Nat.clog 2 u.length ∧
      t.value.2.length = 2^Nat.clog 2 u.length ∧
      t.work ≤ 1+f.length*(16*(u.length+1)) := by
  induction f generalizing s b with
  | nil =>
    have he : s.length = Nat.clog 2 u.length := by simpa using hs.antisymm (by simpa using hf)
    simp [grow,hb,he]
  | cons x f ih =>
    rw [grow,List.length_cons,Nat.succ_mul f.length]
    rw [List.length_cons] at hf
    split
    next ok =>
      have he := Nat.clog_le_of_le_pow ((fits_spec _ _).mp ok |>.trans_eq hb)
      rw [hs.antisymm he] at hb
      exact ⟨hs.antisymm he,hb,by dsimp only; omega⟩
    next no =>
      have hl : b.length < u.length := Nat.lt_of_not_le (fun h => no ((fits_spec _ _).mpr h))
      have ht : s.length < Nat.clog 2 u.length :=
        Nat.lt_of_not_ge fun h => hl.not_ge (hb.symm ▸ (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mp h)
      obtain ⟨ha,hc,hw⟩ := ih (()::s) (b++b)
        (by rw [List.length_cons,List.length_append,hb,pow_succ]; omega) ht
        (by rw [List.length_cons]; omega)
      exact ⟨ha,hc,by dsimp only; omega⟩

end QLDPCEncoding.AdditiveFFT.TaskTape
