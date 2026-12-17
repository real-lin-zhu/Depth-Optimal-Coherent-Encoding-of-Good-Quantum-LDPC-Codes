import QLDPCEncoding.WireShift

namespace QLDPCEncoding.FastLine.NumericRows
open TailEvaluation

abbrev WordPair := List Bool × List Bool
abbrev WordLines := List (List WordPair)

def words (w : ℕ) (ls : Lines) : WordLines :=
  ls.map (List.map (Prod.map (digits w) (digits w)))

def wirePair (w : ℕ) (f : List Bool → Counted (List Bool)) (p : ℕ × ℕ) :
    Counted WordPair := do
  let x ← f (digits w p.1)
  let y ← f (digits w p.2)
  pure (x,y)

def writePairs (w : ℕ) (f : List Bool → Counted (List Bool)) (ls : Lines) :=
  Counted.scan ls fun l =>
    let t := Counted.scan l (wirePair w f)
    (⟨t.value,1+t.work⟩ : Counted _)

def Realizes (w b : ℕ) (g : ℕ → ℕ) (f : List Bool → Counted (List Bool)) :=
  ∀ i < 2^w, (f (digits w i)).value = digits w (g i) ∧ (f (digits w i)).work ≤ b

variable {w b : ℕ} {g : ℕ → ℕ} {f : List Bool → Counted (List Bool)}

theorem Realizes.pairs (hf : Realizes w b g f) (l : List (ℕ × ℕ))
    (h : ∀ p ∈ l, p.1 < 2^w ∧ p.2 < 2^w) :
    let t := Counted.scan l (wirePair w f)
    t.value = (l.map (Prod.map g g)).map (Prod.map (digits w) (digits w)) ∧
    t.work ≤ l.length*(2*b) := by
  constructor
  · rw [Counted.scan_value,List.map_map]
    apply List.map_congr_left
    intro p hp
    obtain ⟨hx,hy⟩ := h p hp
    simp only [wirePair,Counted.bind_value,Counted.pure_value,(hf _ hx).1,(hf _ hy).1]
    rfl
  · apply Counted.scan_work_le
    intro p hp
    obtain ⟨hx,hy⟩ := h p hp
    simp only [wirePair,Counted.bind_work,Counted.pure_work,add_zero,two_mul]
    exact Nat.add_le_add (hf _ hx).2 (hf _ hy).2

theorem Realizes.rows (hf : Realizes w b g f) (ls : Lines)
    (h : ∀ p ∈ ls.flatten, p.1 < 2^w ∧ p.2 < 2^w) :
    let t := writePairs w f ls
    t.value = words w (rename g ls) ∧ t.work ≤ ls.length+ls.flatten.length*(2*b) := by
  induction ls with
  | nil => simp [writePairs,Counted.scan,words,rename]
  | cons l ls ih =>
    rw [List.flatten_cons,List.forall_mem_append] at h
    obtain ⟨he,hw⟩ := hf.pairs l h.1
    obtain ⟨ha,hb⟩ := ih h.2
    simp only [Counted.scan_value,Counted.scan_work] at he hw
    simp only [writePairs,Counted.scan_value,Counted.scan_work,List.sum_cons,rename,words,List.map_cons,he,
      List.length_cons,List.flatten_cons,List.length_append,add_mul] at ha hb ⊢
    exact ⟨congrArg (List.cons _) ha,by omega⟩

theorem shiftRows (a : Shift) (n w : ℕ) (x : NumericRows)
    (hn : 2*n < 2^w) (hx : Bounded (2^w) x) :
    let t := writePairs w (a.run w n) x.layers
    t.value = words w (rename (a.apply n) x.layers) ∧
      t.work ≤ x.volume*(64*(w+1)) := by
  have hf : Realizes w (32*(w+1)) (a.apply n) (a.run w n) :=
    fun i hi => a.run_spec w n i hn hi
  obtain ⟨he,hw⟩ := hf.rows x.layers hx
  refine ⟨he,hw.trans ?_⟩
  unfold volume cells
  ring_nf
  omega

end QLDPCEncoding.FastLine.NumericRows
