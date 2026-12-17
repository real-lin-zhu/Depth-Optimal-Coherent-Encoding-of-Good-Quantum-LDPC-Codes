import QLDPCEncoding.WireTag

namespace QLDPCEncoding.AdditiveFFT

/-- The numeric directory together with its span. Work counts entry visits and
arithmetic on tags, before charging each operation for the operand width. -/
structure KeyBlock where
  span : ℕ
  keys : List ℕ
  work : ℕ

namespace KeyBlock

def raw (span : ℕ) (keys : List ℕ) : KeyBlock :=
  ⟨span,keys,1+keys.length⟩

def append (x y : KeyBlock) : KeyBlock :=
  ⟨x.span+y.span,x.keys ++ y.keys.map (x.span + ·),
    x.work + y.work + 3*(1+x.keys.length+y.keys.length)⟩

def product (x y : KeyBlock) : KeyBlock :=
  let out := x.keys.flatMap fun i => y.keys.map (fun j => j + y.span*i)
  ⟨x.span*y.span,out,x.work+y.work+6*(1+x.keys.length+out.length)⟩

def join (o : KeyBlock) (xs : List KeyBlock) : KeyBlock :=
  let b := (xs.map KeyBlock.span).foldr max 0
  let rows := o.keys.zip xs
  let out := rows.flatMap fun p => p.2.keys.map (fun j => j + b*p.1)
  ⟨o.span*b,out,o.work + (xs.map KeyBlock.work).sum +
    12*(1+xs.length+out.length)⟩

variable {K X Y : Type}

def Represents (z : KeyBlock) (o : VisitOrder X) (t : WireTag X) : Prop :=
  z.span = t.bound ∧ z.keys = o.items.map (fun i => (t.encode i).val)

theorem Represents.append {x y : KeyBlock} {u : VisitOrder X} {v : VisitOrder Y}
    {a : WireTag X} {b : WireTag Y} (hx : x.Represents u a) (hy : y.Represents v b)
    (w : VisitOrder (X ⊕ Y)) (hw : w.items = u.items.map Sum.inl ++ v.items.map Sum.inr) :
    (x.append y).Represents w (a.append b) := by
  unfold Represents KeyBlock.append
  simp only [hx.1,hx.2,hy.1,hy.2,hw,List.map_append,List.map_map,Function.comp_def]
  exact ⟨rfl,rfl⟩

private theorem together (l : List K) (f : K → ℕ) (g : K → KeyBlock) :
    (l.map f).zip (l.map g) = l.map fun i => (f i,g i) := by
  induction l <;> simp_all

theorem Represents.join {T : K → Type} {o : VisitOrder K} {k : WireTag K}
    {x : KeyBlock} (hx : x.Represents o k)
    (v : ∀ i, VisitOrder (T i)) (t : ∀ i, WireTag (T i)) (f : K → KeyBlock)
    (hf : ∀ i, (f i).Represents (v i) (t i)) :
    (x.join (o.items.map f)).Represents (o.join v) (WireTag.family k o t) := by
  have hb : (o.items.map f).map KeyBlock.span = o.items.map fun i => (t i).bound := by
    rw [List.map_map]
    exact List.map_congr_left (fun i _ => (hf i).1)
  unfold Represents KeyBlock.join
  simp only [hb,hx.1,hx.2,together,List.flatMap_map,Function.comp_def,VisitOrder.join_map]
  refine ⟨rfl,List.flatMap_congr fun i _ => ?_⟩
  rw [(hf i).2,List.map_map]
  rfl

end KeyBlock
end QLDPCEncoding.AdditiveFFT
