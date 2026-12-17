import QLDPCEncoding.WireOrder

namespace QLDPCEncoding.AdditiveFFT.WireOrder

variable {K X Y : Type} {T : K → Type} {n : ℕ}

def size (o : WireOrder X) := o.items.length
def visits (o : WireOrder X) := o.scan.work

theorem scan_length (o : WireOrder X) : o.scan.keys.length = o.size := by
  rw [o.correct.2,List.length_map]; rfl

theorem numbered_cost (e : Fin n ≃ X) :
    (numbered e).visits = 1 + (numbered e).size ∧ (numbered e).size = n := by
  simp [visits,numbered,KeyBlock.raw,size,sites]

theorem masks_cost [DecidableEq X] (e : Fin n ≃ X) :
    (masks e).visits = 1 + (masks e).size ∧ (masks e).size = 2^n := by
  exact ⟨congrArg (1 + ·) (scan_length (masks e)),(subsets_spec e).2.2⟩

theorem active_cost [DecidableEq X] (e : Fin n ≃ X) (k : ℕ) :
    (active e k).visits = 1 + (active e k).size :=
  congrArg (1 + ·) (scan_length (active e k))

theorem append_size (x : WireOrder X) (y : WireOrder Y) :
    (x.append y).size = x.size + y.size := by
  simp only [size,append,List.length_append,List.length_map]

theorem append_visits (x : WireOrder X) (y : WireOrder Y) :
    (x.append y).visits = x.visits + y.visits + 3*(1+x.size+y.size) := by
  rw [← x.scan_length,← y.scan_length]; rfl

theorem pairs_size (x : WireOrder X) (y : WireOrder Y) :
    (x.pairs y).size = x.size * y.size := by
  letI := Fintype.ofEquiv _ x.position.symm
  letI := Fintype.ofEquiv _ y.position.symm
  simp only [size,length,Fintype.card_prod]

theorem pairs_visits (x : WireOrder X) (y : WireOrder Y) :
    (x.pairs y).visits = x.visits + y.visits + 6*(1+x.size+(x.pairs y).size) := by
  rw [← x.scan_length,← scan_length]; rfl

theorem family_visits [DecidableEq K] (o : WireOrder K) (f : ∀ i, WireOrder (T i)) :
    (family o f).visits = o.visits + (o.items.map fun i => (f i).visits).sum +
      12*(1+o.size+(family o f).size) := by
  rw [← scan_length (family o f)]
  simp only [visits,family,KeyBlock.join,List.map_map,List.length_map]
  rfl

theorem family_size [DecidableEq K] (o : WireOrder K) (f : ∀ i, WireOrder (T i)) :
    (family o f).size = (o.items.map fun i => (f i).size).sum := by
  simp [size,family,VisitOrder.join,List.length_flatMap,Function.comp_def]

theorem family_bound [DecidableEq K] (o : WireOrder K) (f : ∀ i, WireOrder (T i))
    {a b : ℕ} (h : ∀ i, (f i).visits ≤ a+b*(f i).size) :
    (family o f).visits ≤ o.visits + (a*o.size + b*(family o f).size) +
      12*(1+o.size+(family o f).size) := by
  rw [family_visits,family_size]
  apply Nat.add_le_add_right
  apply Nat.add_le_add_left
  suffices ∀ l : List K, (l.map fun i => (f i).visits).sum ≤
      a*l.length + b*(l.map fun i => (f i).size).sum from this o.items
  intro l
  induction l with
  | nil => simp
  | cons i l ih =>
    simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.mul_succ,mul_add]
    have := h i
    omega

end QLDPCEncoding.AdditiveFFT.WireOrder
