import QLDPCEncoding.KernelNumbering

namespace QLDPCEncoding.FastLine.NumericRows
open AdditiveFFT TailProjection

variable {X Y I G : Type} {n : ℕ}

def convert (o : Fin n ≃ X) (p : Fin n ≃ Y) (e : X ≃ Y) (i : ℕ) :=
  if hi : i < n then (p.symm (e (o ⟨i,hi⟩))).val
  else if hj : i < 2*n then n+(p.symm (e (o ⟨i-n,by omega⟩))).val
  else i

def reindex (o : Fin n ≃ X) (p : Fin n ≃ Y) (e : X ≃ Y) (a : NumericRows) : NumericRows :=
  ⟨a.span,rename (convert o p e) a.layers,a.directory⟩

variable [DecidableEq X] [DecidableEq Y]
theorem reindex_spec (o : Fin n ≃ X) (p : Fin n ≃ Y) (e : X ≃ Y) (a : TailImage X) :
    ofRows (numericOrder p) (relabelRows e a) =
      reindex o p e (ofRows (numericOrder o) a) := by
  have ho : (numericOrder o).items.length = n := (Ordinals.numbered o).length
  have hp : (numericOrder p).items.length = n := (Ordinals.numbered p).length
  let x := WireOrder.labels (numericOrder o)
  let y := WireOrder.labels (numericOrder p)
  have hx (i : X) : x.code i = (o.symm i).val := (Ordinals.numbered o).code i
  have hy (i : Y) : y.code i = (p.symm i).val := (Ordinals.numbered p).code i
  unfold ofRows reindex
  congr 1
  apply embed
  rintro (i|j|w)
  · change y.code (e i) = convert o p e (x.code i)
    rw [hy,hx,convert,dif_pos (o.symm i).isLt]
    simp
  · change (numericOrder p).items.length + y.code (e j) =
      convert o p e ((numericOrder o).items.length + x.code j)
    rw [hp,ho,hy,hx,convert,dif_neg (by omega),dif_pos (by omega)]
    simp
  · let z := a.1.order.code w
    change (numericOrder p).items.length + ((numericOrder p).items.length+z) =
      convert o p e ((numericOrder o).items.length + ((numericOrder o).items.length+z))
    rw [ho,hp,convert,dif_neg (by omega),dif_neg (by omega)]

variable [Group G]

def translations (o : Fin n ≃ (I × G)) (go : VisitOrder G)
    (ts : List (TranslationTerm I I G)) : NumericRows :=
  ⟨0,ts.map fun t => go.items.map fun g =>
    ((o.symm (t.source,g)).val,n+(o.symm (t.destination,t.shift*g)).val),.raw 0 []⟩

theorem translations_spec [DecidableEq I] [DecidableEq G] (o : Fin n ≃ (I × G))
    (go : VisitOrder G) (ts : List (TranslationTerm I I G)) :
    ofRows (numericOrder o) (sparseRows go ts) = translations o go ts := by
  let x := WireOrder.labels (numericOrder o)
  have hx (i : I × G) : x.code i = (o.symm i).val := (Ordinals.numbered o).code i
  unfold ofRows translations
  congr 1
  simp only [points,sparseRows,CNOT.embedLayers,termLayer,termEdges,List.map_map,Function.comp_def]
  apply List.map_congr_left
  intro t _
  apply List.map_congr_left
  intro g _
  change (x.code (t.source,g),(numericOrder o).items.length+x.code (t.destination,t.shift*g)) = _
  rw [hx,hx,show (numericOrder o).items.length = n from (Ordinals.numbered o).length]

end QLDPCEncoding.FastLine.NumericRows
