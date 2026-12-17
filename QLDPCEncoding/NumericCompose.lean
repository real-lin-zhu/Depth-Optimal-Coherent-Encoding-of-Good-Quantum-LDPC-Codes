import QLDPCEncoding.NumericTail
import QLDPCEncoding.GeneratedBranches

namespace QLDPCEncoding.FastLine.NumericRows
open TailProjection AdditiveFFT

variable {I X : Type} [DecidableEq I] (o : VisitOrder I)
    (a b : TailImage I)

theorem points_append (f : X → ℕ) (l r : List (List (CNOT X))) :
    points f (l ++ r) = points f l ++ points f r := List.map_append

theorem label_lt (i : I) : (WireOrder.labels o).code i < o.items.length :=
  ((WireOrder.labels o).tag.encode i).isLt

def plus (n : ℕ) (x y : NumericRows) : NumericRows :=
  ⟨x.span+y.span,x.layers ++ rename (fun i => if i < 2*n then i else x.span+i) y.layers,
    x.directory.append y.directory⟩

theorem plus_spec : ofRows o (sumRows a b) =
    plus o.items.length (ofRows o a) (ofRows o b) := by
  let n := o.items.length
  let f := (WireOrder.labels o).code
  unfold ofRows plus
  congr 1
  change points (order o (sumRows a b)).code (_ ++ _) = _
  erw [points_append]
  congr 1
  · let u : a.1.carrier ↪ a.1.carrier ⊕ b.1.carrier := ⟨Sum.inl,Sum.inl_injective⟩
    have he := embed (order o a).code (order o (sumRows a b)).code
      (extendBank u) id (by rintro (i|j|w) <;> rfl) a.2
    erw [he]
    simp [rename]
  · apply embed
    rintro (i|j|w)
    · change f i = if f i < 2*n then f i else _
      rw [if_pos (by have h : f i < n := label_lt o i; omega)]
    · change n+f j = if n+f j < 2*n then n+f j else _
      rw [if_pos (by have h : f j < n := label_lt o j; omega)]
    · let s := a.1.order.tag.bound
      let z := b.1.order.code w
      change n+(n+(s+z)) = if n+(n+z) < 2*n then _ else s+(n+(n+z))
      split <;> omega

def first (n i : ℕ) := if i < n then i else n+i

def next (n s i : ℕ) :=
  if i < n then n+(n+i) else if i < 2*n then i else n+(s+i)

def compose (n : ℕ) (x y : NumericRows) : NumericRows :=
  let l := rename (first n) x.layers
  ⟨n+(x.span+y.span),l ++ rename (next n x.span) y.layers ++ l,
    (KeyBlock.raw n (List.range n)).append (x.directory.append y.directory)⟩

variable [Fintype I]

theorem compose_spec : ofRows o (thenRows o a b) =
    compose o.items.length (ofRows o a) (ofRows o b) := by
  let n := o.items.length
  let f := (WireOrder.labels o).code
  let s := a.1.order.tag.bound
  unfold ofRows compose
  congr 1
  change points (order o (thenRows o a b)).code (CleanAddition.composeLayers a.2 b.2) = _
  erw [CleanAddition.composeLayers,points_append,points_append]
  have left : ∀ i : I, f i < n := label_lt o
  congr 1
  · congr 1
    · apply embed
      rintro (i|j|w)
      · change f i = first n (f i)
        rw [first,if_pos (left i)]
      · change n+(n+f j) = first n (n+f j)
        unfold first
        split <;> omega
      · let z := a.1.order.code w
        change n+(n+(n+z)) = first n (n+(n+z))
        unfold first
        split <;> omega
    · apply embed
      rintro (i|j|w)
      · change n+(n+f i) = next n s (f i)
        rw [next,if_pos (left i)]
      · change n+f j = next n s (n+f j)
        have := left j
        unfold next
        split_ifs <;> omega
      · let z := b.1.order.code w
        change n+(n+(n+(s+z))) = next n s (n+(n+z))
        unfold next
        split_ifs <;> omega
  · apply embed
    rintro (i|j|w)
    · change f i = first n (f i)
      rw [first,if_pos (left i)]
    · change n+(n+f j) = first n (n+f j)
      unfold first
      split <;> omega
    · let z := a.1.order.code w
      change n+(n+(n+z)) = first n (n+(n+z))
      unfold first
      split <;> omega

end QLDPCEncoding.FastLine.NumericRows
