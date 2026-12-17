import QLDPCEncoding.NumericKernel

namespace QLDPCEncoding.FastLine.NumericRows
abbrev Lines := List (List (ℕ × ℕ))

/-- Count one header per layer, including empty layers, and one pair per gate. -/
def cells (l : Lines) := l.length+l.flatten.length

@[simp] theorem cells_append (l r : Lines) : cells (l++r) = cells l+cells r := by
  simp only [cells,List.flatten_append,List.length_append]
  omega

@[simp] theorem cells_rename (f : ℕ → ℕ) (l : Lines) : cells (rename f l) = cells l := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    change cells ([a.map (Prod.map f f)] ++ rename f l) = cells ([a] ++ l)
    rw [cells_append,cells_append,ih]
    simp [cells]

@[simp] theorem cells_reverse (l : Lines) : cells (l.reverse.map List.reverse) = cells l := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.reverse_cons,List.map_append,cells_append,ih]
    change _ = cells ([a] ++ l)
    rw [cells_append,add_comm]
    simp [cells]

theorem cells_repeat (k : ℕ) (l : Lines) :
    cells (List.replicate k l).flatten = k*cells l := by
  induction k with
  | zero => simp [cells]
  | succ k ih =>
    rw [List.replicate_succ,List.flatten_cons,cells_append,ih,Nat.succ_mul,add_comm]

def volume (a : NumericRows) := 1+cells a.layers

theorem volume_ofRows {I : Type} [DecidableEq I] (o : VisitOrder I)
    (a : TailProjection.TailImage I) :
    (ofRows o a).volume = 1+(a.2.length+a.2.flatten.length) := by
  simp only [volume,cells,ofRows,points,List.length_map,← List.map_flatten]

theorem volume_plus (n : ℕ) (x y : NumericRows) :
    (plus n x y).volume = x.volume+y.volume-1 := by
  simp only [plus,volume,cells_append,cells_rename]
  omega

theorem volume_compose (n : ℕ) (x y : NumericRows) :
    (compose n x y).volume = 2*x.volume+y.volume-2 := by
  simp only [compose,volume,cells_append,cells_rename]
  omega

@[simp] theorem cells_ladder (n : ℕ) (f : ℕ → ℕ × ℕ) : cells (ladder n f) = 1+n := by
  simp [cells,ladder]

theorem volume_dyadic (n k : ℕ) (x : NumericRows) :
    (dyadic n x k).volume = 1+4*(1+n)+8*(2^k*cells x.layers) := by
  simp only [volume,dyadic,cycles,cells_append,cells_reverse,cells_rename,cells_repeat,cells_ladder]
  ring

theorem volume_lift (n q : ℕ) (x : NumericRows) :
    (lift n q x).volume = 1+(x.layers.length+q*x.layers.flatten.length) := by
  let f := liftLayer n q x.span
  have aux (l : List (ℕ × ℕ)) : (f l).length = q*l.length := by
    simp [f,liftLayer_eq,List.length_flatMap]
  change 1+cells (x.layers.map f) = _
  unfold cells
  rw [List.length_map]
  suffices h : ∀ l : Lines, (l.map f).flatten.length = q*l.flatten.length by rw [h]
  intro l
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons,List.flatten_cons,List.length_append,aux,ih,Nat.mul_add]

end QLDPCEncoding.FastLine.NumericRows
