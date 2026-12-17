import QLDPCEncoding.NumericCompose

namespace QLDPCEncoding.FastLine.NumericRows
open TailProjection AdditiveFFT BorrowedReadout

variable {I X : Type} [DecidableEq I] (o : VisitOrder I) (a : TailImage I)

def swap (n i : ℕ) := if i < n then n+i else if i < 2*n then i-n else i

def cycles (n k : ℕ) (x : NumericRows) :=
  (List.replicate (2^k) (rename (swap n) x.layers ++ x.layers)).flatten

theorem cycles_spec (k : ℕ) :
    points (order o a).code (repeatPair a.2 (2^k)) =
      cycles o.items.length k (ofRows o a) := by
  let n := o.items.length
  let f := (WireOrder.labels o).code
  have he : points (order o a).code (CNOT.embedLayers flipBank.toEmbedding a.2) =
      rename (swap n) (ofRows o a).layers := by
    apply embed
    rintro (i|j|w)
    · change n+f i = swap n (f i)
      rw [swap,if_pos (label_lt o i)]
    · have ht : f j < n := label_lt o j
      change f j = swap n (n+f j)
      unfold swap
      split_ifs <;> omega
    · let z := a.1.order.code w
      change n+(n+z) = swap n (n+(n+z))
      unfold swap
      split_ifs <;> omega
  unfold cycles repeatPair
  simp only [points,List.map_flatten,List.map_replicate,List.map_append] at he ⊢
  rw [he]
  rfl

def ladder (n : ℕ) (f : ℕ → ℕ × ℕ) := [(List.range n).map f]

theorem ladder_spec (f : ℕ → ℕ × ℕ) :
    ladder o.items.length f = [o.items.map (fun i => f ((WireOrder.labels o).code i))] := by
  have he : o.items.map (WireOrder.labels o).code = List.range o.items.length :=
    (WireOrder.labels o).scan_keys.symm
  rw [ladder,← he,List.map_map]
  rfl

def identity (n : ℕ) : NumericRows := ⟨0,ladder n (fun i => (i,n+i)),.raw 0 []⟩

def dyadic (n : ℕ) (x : NumericRows) (k : ℕ) : NumericRows :=
  let body := cycles n k x
  let inside := rename (fun i => n+(n+i)) body
  let port := ladder n (fun i => (n+(n+(n+i)),n+i))
  let u := inside ++ port ++ inside.reverse.map List.reverse
  let v := ladder n (fun i => (i,n+(n+i)))
  let r := KeyBlock.raw n (List.range n)
  ⟨n+(n+x.span),v ++ u ++ v ++ u,r.append (r.append x.directory)⟩

theorem backwards (f : X → ℕ) (l : List (List (CNOT X))) :
    points f (CNOT.reverseLayers l) = (points f l).reverse.map List.reverse := by
  simp only [points,CNOT.reverseLayers,List.map_reverse,List.map_map,Function.comp_def]

variable [Fintype I]

theorem identity_spec : ofRows o (unitRows o) = identity o.items.length := by
  unfold identity
  rw [ladder_spec]
  unfold ofRows
  congr 1
  change points (order o (unitRows o)).code (copyRows o) = _
  erw [points,copyRows,CNOT.embedLayers,localCopy,List.map_cons,List.map_nil,
    List.map_map,List.map_map,List.map_map]
  rfl

theorem dyadic_spec (k : ℕ) :
    ofRows o (dyadicRows o a k) = dyadic o.items.length (ofRows o a) k := by
  let n := o.items.length
  let f := (order o (dyadicRows o a k)).code
  let l := repeatPair a.2 (2^k)
  have hp : points f (CNOT.embedLayers place l) =
      rename (fun i => n+(n+i)) (cycles n k (ofRows o a)) := by
    rw [← cycles_spec]
    apply embed
    intro i
    rfl
  have hr : points f (CNOT.embedLayers place (CNOT.reverseLayers l)) =
      (points f (CNOT.embedLayers place l)).reverse.map List.reverse := by
    rw [← backwards]
    simp only [CNOT.reverseLayers,CNOT.embedLayers,List.map_reverse,List.map_map,Function.comp_def]
  have hu : points f [localCopy readout o.items] =
      ladder n (fun i => (n+(n+(n+i)),n+i)) := by
    rw [ladder_spec o]
    simp only [points,localCopy,List.map_cons,List.map_nil,List.map_map,Function.comp_def]
    rfl
  have hv : points f [localCopy load o.items] = ladder n (fun i => (i,n+(n+i))) := by
    rw [ladder_spec o]
    simp only [points,localCopy,List.map_cons,List.map_nil,List.map_map,Function.comp_def]
    rfl
  unfold ofRows dyadic
  congr 1
  change points f (orderedCircuit o o l) = _
  erw [orderedCircuit,points_append,points_append,points_append,points_append,points_append,
    hr,hp,hu,hv]
  rfl

end QLDPCEncoding.FastLine.NumericRows
