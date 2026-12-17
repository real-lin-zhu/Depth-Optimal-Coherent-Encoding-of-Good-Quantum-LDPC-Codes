import QLDPCEncoding.TailEndpoints

namespace QLDPCEncoding.FastLine
open TailProjection AdditiveFFT BitListing

/-- All operands are ordinal input/output indices or scratch keys.
The span includes holes in a scratch directory. -/
structure NumericRows where
  span : ℕ
  layers : List (List (ℕ × ℕ))
  directory : KeyBlock

variable {I X Y : Type}

namespace NumericRows

def points (f : X → ℕ) (ls : List (List (CNOT X))) :=
  ls.map (List.map fun g => (f g.control,f g.target))

def rename (g : ℕ → ℕ) (ls : List (List (ℕ × ℕ))) := ls.map (List.map (Prod.map g g))

theorem embed (f : X → ℕ) (r : Y → ℕ) (e : X ↪ Y) (g : ℕ → ℕ)
    (h : ∀ i, r (e i) = g (f i)) (ls : List (List (CNOT X))) :
    points r (CNOT.embedLayers e ls) = rename g (points f ls) := by
  simp only [CNOT.embedLayers,points,rename,List.map_map,Function.comp_def]
  apply List.map_congr_left
  intro l _
  apply List.map_congr_left
  intro t _
  exact Prod.ext (h t.control) (h t.target)

def pairUp : List ℕ → List (ℕ × ℕ)
  | a::b::l => (a,b)::pairUp l
  | _ => []

theorem pairUp_spec (f : X → ℕ) (l : List (CNOT X)) :
    pairUp (l.flatMap fun g => [f g.control,f g.target]) =
      l.map (fun g => (f g.control,f g.target)) := by
  induction l with
  | nil => rfl
  | cons g l ih => simp [pairUp,ih]

def rebuild (block : KeyBlock) (lengths : List ℕ) (keys : List ℕ) : NumericRows :=
  ⟨block.span,refill lengths (pairUp keys),block⟩

variable [DecidableEq I] (o : VisitOrder I)
def order (a : TailImage I) :=
  let i := WireOrder.labels o
  i.append (i.append a.1.order)

def ofRows (a : TailImage I) : NumericRows :=
  ⟨a.1.order.tag.bound,points (order o a).code a.2,a.1.order.scan⟩

theorem rebuild_spec (a : TailImage I) :
    let f := (order o a).code
    rebuild a.1.order.scan (a.2.map List.length)
      (a.2.flatten.flatMap fun g => [f g.control,f g.target]) = ofRows o a := by
  intro f
  unfold rebuild
  rw [pairUp_spec,refill_map,a.1.order.correct.1]
  rfl

end NumericRows
end QLDPCEncoding.FastLine
