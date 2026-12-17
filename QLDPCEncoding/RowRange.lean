import QLDPCEncoding.NumericWidth

namespace QLDPCEncoding.FastLine.NumericRows

def InRange (b : ℕ) (ls : Lines) :=
  ∀ p ∈ ls.flatten, p.1 < b ∧ p.2 < b

variable {a b n q : ℕ} {ls rs : Lines} {x y : NumericRows}

theorem InRange.mono (h : InRange a ls) (hab : a ≤ b) : InRange b ls :=
  fun p hp => ⟨(h p hp).1.trans_le hab,(h p hp).2.trans_le hab⟩

theorem InRange.append (h : InRange b ls) (k : InRange b rs) : InRange b (ls ++ rs) := by
  rw [InRange,List.flatten_append,List.forall_mem_append]
  exact ⟨h,k⟩

theorem InRange.renameBy (h : InRange a ls) (f : ℕ → ℕ) (hf : ∀ i < a, f i < b) :
    InRange b (rename f ls) := by
  intro p hp
  simp only [rename,← List.map_flatten,List.mem_map] at hp
  obtain ⟨u,hu,rfl⟩ := hp
  exact ⟨hf _ (h u hu).1,hf _ (h u hu).2⟩

theorem InRange.back (h : InRange b ls) : InRange b (ls.reverse.map List.reverse) := by
  intro p hp
  obtain ⟨l,hl,hp⟩ := List.mem_flatten.mp hp
  obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hl
  exact h p (List.mem_flatten.mpr ⟨z,List.mem_reverse.mp hz,List.mem_reverse.mp hp⟩)

theorem InRange.ladder (f : ℕ → ℕ × ℕ) (hf : ∀ i < n, (f i).1 < b ∧ (f i).2 < b) :
    InRange b (NumericRows.ladder n f) := by
  intro p hp
  simp only [NumericRows.ladder,List.flatten_cons,List.flatten_nil,List.append_nil,List.mem_map] at hp
  obtain ⟨i,hi,rfl⟩ := hp
  exact hf i (List.mem_range.mp hi)

def WellFormed (n : ℕ) (x : NumericRows) := InRange (extent n x) x.layers

theorem WellFormed.ofRows {I : Type} [DecidableEq I] (o : VisitOrder I)
    (a : TailProjection.TailImage I) : WellFormed o.items.length (NumericRows.ofRows o a) :=
  bounded_ofRows o a le_rfl

theorem WellFormed.identity (n : ℕ) : WellFormed n (NumericRows.identity n) :=
  InRange.ladder _ (by intro i hi; simp [extent,NumericRows.identity]; omega)

theorem WellFormed.plus (hx : WellFormed n x) (hy : WellFormed n y) :
    WellFormed n (NumericRows.plus n x y) := by
  apply InRange.append (InRange.mono hx (plus_extent n x y).1)
  apply InRange.renameBy hy
  intro i hi
  simp only [extent,NumericRows.plus] at hi ⊢
  split <;> omega

theorem WellFormed.compose (hx : WellFormed n x) (hy : WellFormed n y) :
    WellFormed n (NumericRows.compose n x y) := by
  have h₁ : InRange (extent n (NumericRows.compose n x y)) (rename (first n) x.layers) := by
    apply InRange.renameBy hx
    intro i hi
    simp only [first,extent,NumericRows.compose] at hi ⊢
    split <;> omega
  refine (h₁.append (InRange.renameBy hy _ ?_)).append h₁
  intro i hi
  simp only [next,extent,NumericRows.compose] at hi ⊢
  split_ifs <;> omega

theorem WellFormed.cycles (hx : WellFormed n x) (k : ℕ) :
    InRange (extent n x) (NumericRows.cycles n k x) := by
  have h := InRange.append (InRange.renameBy hx (swap n) (b := extent n x) (by
    intro i hi
    unfold swap
    unfold extent at hi ⊢
    split_ifs <;> omega)) hx
  unfold NumericRows.cycles
  generalize 2^k = r
  induction r with
  | zero => simp [InRange]
  | succ r ih => rw [List.replicate_succ,List.flatten_cons]; exact h.append ih

theorem WellFormed.dyadic (hx : WellFormed n x) (k : ℕ) :
    WellFormed n (NumericRows.dyadic n x k) := by
  let b := extent n (NumericRows.dyadic n x k)
  have hi := (hx.cycles k).renameBy (fun i => n+(n+i)) (b := b) (by
    intro i hi
    simp only [b,extent,NumericRows.dyadic] at *
    omega)
  have hp : InRange b (ladder n (fun i => (n+(n+(n+i)),n+i))) :=
    InRange.ladder _ (by intro i h; simp only [b,extent,NumericRows.dyadic]; omega)
  have hv : InRange b (ladder n (fun i => (i,n+(n+i)))) :=
    InRange.ladder _ (by intro i h; simp only [b,extent,NumericRows.dyadic]; omega)
  have hu := (hi.append hp).append hi.back
  exact ((hv.append hu).append hv).append hu

theorem WellFormed.lift (hx : WellFormed n x) (q : ℕ) :
    WellFormed (n*q) (NumericRows.lift n q x) := by
  intro p hp
  obtain ⟨l,hl,hp⟩ := List.mem_flatten.mp hp
  obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hl
  rw [liftLayer_eq] at hp
  obtain ⟨i,hi,hp⟩ := List.mem_flatMap.mp hp
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hp
  have hi' := List.mem_range.mp hi
  have h := hx r (List.mem_flatten.mpr ⟨z,hz,hr⟩)
  have aux (j : ℕ) (hj : j < extent n x) :
      liftIndex n q x.span i j < extent (n*q) (NumericRows.lift n q x) := by
    unfold liftIndex
    split
    · rw [lift_extent]
      have hh := Nat.mul_le_mul_left q hj
      rw [Nat.mul_succ] at hh
      omega
    · rename_i hge
      have hs := Nat.mul_le_mul_left x.span hi'
      rw [Nat.mul_succ] at hs
      simp only [extent,NumericRows.lift] at hj ⊢
      rw [Nat.mul_comm q x.span]
      omega
  exact ⟨aux _ h.1,aux _ h.2⟩

theorem WellFormed.correct {l h p : NumericRows} (hx : WellFormed n x) (hl : WellFormed n l)
    (hp : WellFormed n p) (hh : WellFormed n h) :
    WellFormed n (NumericRows.correct n x l p h) :=
  let hw := (WellFormed.identity n).plus (hl.compose hx)
  let hv := hw.compose hp
  (hl.plus hv).plus ((hw.plus (hv.compose hx)).compose hh)

theorem WellFormed.seed {l h : NumericRows} (hx : WellFormed n x) (hl : WellFormed n l)
    (hh : WellFormed n h) (j k : ℕ) : WellFormed n (NumericRows.seed n x l h j k) :=
  hx.correct hl (hx.dyadic (j+k)) hh

theorem WellFormed.recurse {l h z : NumericRows} (hx : WellFormed n x) (hl : WellFormed n l)
    (hh : WellFormed n h) (hz : WellFormed n z) (k : ℕ) :
    WellFormed n (NumericRows.recurse n x l h z k) :=
  hx.correct hl (((hz.compose hx).dyadic k).compose hz) hh

theorem WellFormed.reindex {X Y : Type} (hx : WellFormed n x)
    (o : Fin n ≃ X) (p : Fin n ≃ Y) (e : X ≃ Y) :
    WellFormed n (NumericRows.reindex o p e x) := by
  apply InRange.renameBy hx
  intro i hi
  simp only [extent,NumericRows.reindex,convert] at hi ⊢
  split_ifs <;> omega

end QLDPCEncoding.FastLine.NumericRows
