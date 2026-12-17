import QLDPCEncoding.BitStore
import QLDPCEncoding.SubsetSweep

namespace QLDPCEncoding.TailEvaluation
open AdditiveFFT TailProjection

namespace BitStore

def run (w : ℕ) : List (ℕ × ℕ) → BitStore → Counted (Option BitStore)
  | [], t => pure (some t)
  | (i,j)::gs, t =>
    if i < 2^w ∧ j < 2^w then
      let a := digits w i
      let b := digits w j
      let x := t.read a
      let y := t.read b
      let u := t.put (y.value+x.value) b
      let z := run w gs u.value
      ⟨z.value,4*w+7+x.work+y.work+u.work+z.work⟩
    else ⟨none,4*w+7⟩

theorem run_spec (w : ℕ) (gs : List (ℕ × ℕ)) (t : BitStore) :
    let z := run w gs t
    z.value.map (fun a => a.vector w) = executePairs gs (t.vector w) ∧
    z.work ≤ gs.length*(8*w+10) := by
  induction gs generalizing t with
  | nil => simp [run,executePairs]
  | cons g gs ih =>
    obtain ⟨i,j⟩ := g
    by_cases hi : i < 2^w
    · by_cases hj : j < 2^w
      · let x := t.get w j + t.get w i
        obtain ⟨he,hw⟩ := ih (t.put x (digits w j)).value
        rw [vector_put t w j hj] at he
        simp only [run,if_pos (And.intro hi hj),executePairs,dif_pos hi,dif_pos hj,
          put_work,read_work,width,List.length_cons,Nat.succ_mul gs.length]
        constructor
        · simpa [vector,x,get] using he
        · unfold x get at hw
          omega
      · simp [run,executePairs,hj,Nat.succ_mul]; omega
    · simp [run,executePairs,hi,Nat.succ_mul]; omega

end BitStore

def indexedPass (d : ℕ) (a : Vector Bit (2^d)) : Counted (Option BitStore) := do
  let ls ← numericTransform d
  let t ← BitStore.load d 0 a.toList
  BitStore.run d ls.flatten t

theorem indexedPass_spec (d : ℕ) (a : Vector Bit (2^d)) :
    let t := indexedPass d a
    t.value.map (fun z => z.vector d) = (numericPass d a).value ∧
    t.work ≤ (numericPass d a).work + (1+2^d*(4*d+3)) := by
  have h := BitStore.run_spec d (numericTransform d).value.flatten (BitStore.load d 0 a.toList).value
  rw [BitStore.vector_load] at h
  simp only [indexedPass,numericPass,Counted.bind_value,Counted.bind_work,
    BitStore.load_work,Vector.length_toList]
  exact ⟨h.1,by have := h.2; omega⟩

theorem indexedPass_hit {w : ℕ} {a b : Vector Bit (2^w)}
    (h : (numericPass w a).value = some b) (i : Fin (2^w)) :
    (indexedPass w a).value.map (fun t => t.get w i.val) = some b[i.val] := by
  have he := (indexedPass_spec w a).1.trans h
  obtain ⟨t,ht,rfl⟩ := Option.map_eq_some_iff.mp he
  simp [ht,BitStore.vector]

end QLDPCEncoding.TailEvaluation
