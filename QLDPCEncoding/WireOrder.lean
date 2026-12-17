import QLDPCEncoding.OrderedCopy
import QLDPCEncoding.ChildOrder
import QLDPCEncoding.KeyBlock

namespace QLDPCEncoding.AdditiveFFT

/-- A finite register with an executable enumeration in both directions. -/
structure WireOrder (X : Type) extends VisitOrder X where
  dec : DecidableEq X
  tag : WireTag X
  scan : KeyBlock
  correct : scan.Represents toVisitOrder tag

namespace WireOrder
variable {X Y K : Type} {n : ℕ}

def raw (o : VisitOrder X) (dec : DecidableEq X) (t : WireTag X) : WireOrder X :=
  ⟨o,dec,t,.raw t.bound (o.items.map fun i => (t.encode i).val),rfl,rfl⟩

def position (o : WireOrder X) : X ≃ Fin o.items.length := by
  letI := o.dec
  exact ⟨fun x => ⟨_,List.idxOf_lt_length_iff.mpr (o.all x)⟩,o.items.get,
    fun _ => List.getElem_idxOf _,fun i => Fin.ext (List.get_idxOf o.unique i)⟩

theorem length [Fintype X] (o : WireOrder X) : o.items.length = Fintype.card X :=
  (Fintype.card_fin _).symm.trans (Fintype.card_congr o.position.symm)

def numbered (e : Fin n ≃ X) : WireOrder X :=
  ⟨⟨_,(sites_spec e).1,(sites_spec e).2⟩,Function.Injective.decidableEq e.symm.injective,.numbered e,
    .raw n ((List.finRange n).map Fin.val),rfl,by
      change _ = (sites e).map (fun i => (e.symm i).val)
      simp [KeyBlock.raw,sites,List.map_map,Function.comp_def]⟩

def empty : WireOrder Empty := ⟨⟨[],by simp,fun x => nomatch x⟩,inferInstance,.empty,.raw 0 [],rfl,rfl⟩

def labels [DecidableEq K] (o : VisitOrder K) : WireOrder K :=
  ⟨o,inferInstance,⟨o.items.length,⟨fun k => ⟨_,List.idxOf_lt_length_iff.mpr (o.all k)⟩,by
    intro i j e
    have h := congrArg o.items.get e
    exact (List.getElem_idxOf (List.idxOf_lt_length_iff.mpr (o.all i))).symm.trans
      (h.trans (List.getElem_idxOf (List.idxOf_lt_length_iff.mpr (o.all j))))⟩⟩,
    .raw o.items.length (List.range o.items.length),rfl,by
      change List.range o.items.length = o.items.map (fun x => o.items.idxOf x)
      apply List.ext_getElem
      · simp
      intro i hi hi'
      have ht : i < o.items.length := by simpa using hi
      rw [List.getElem_range,List.getElem_map]
      exact (List.get_idxOf o.unique ⟨i,ht⟩).symm⟩

def pairs (x : WireOrder X) (y : WireOrder Y) : WireOrder (X × Y) :=
  letI := x.dec
  letI := y.dec
  let o := x.toVisitOrder.join (V := fun _ => Y) fun _ => y.toVisitOrder
  let e := Equiv.sigmaEquivProd X Y
  ⟨⟨o.items.map e,o.unique.map e.injective,fun z =>
    List.mem_map.mpr ⟨e.symm z,o.all _,e.apply_symm_apply _⟩⟩,inferInstance,x.tag.pairs y.tag,
    .product x.scan y.scan,by
      refine ⟨congrArg₂ Nat.mul x.correct.1 y.correct.1,?_⟩
      simp only [KeyBlock.product,x.correct.2,y.correct.2,List.flatMap_map,List.map_flatMap,List.map_map,
        Function.comp_def,o,VisitOrder.join_map,y.correct.1]
      rfl⟩

def append (x : WireOrder X) (y : WireOrder Y) : WireOrder (X ⊕ Y) :=
  letI := x.dec
  letI := y.dec
  ⟨⟨x.items.map Sum.inl ++ y.items.map Sum.inr,by
    refine List.nodup_append.mpr ⟨x.unique.map Sum.inl_injective,
      y.unique.map Sum.inr_injective,?_⟩
    intro a ha b hb he
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp ha
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp hb
    exact Sum.inl_ne_inr he,by
    rintro (a|b) <;> simp [x.all,y.all]⟩,inferInstance,x.tag.append y.tag,
    x.scan.append y.scan,x.correct.append y.correct _ rfl⟩

def family [DecidableEq K] {T : K → Type} (o : WireOrder K) (f : ∀ i, WireOrder (T i)) :
    WireOrder (Σ i, T i) :=
  letI : ∀ i, DecidableEq (T i) := fun i => (f i).dec
  ⟨o.toVisitOrder.join fun i => (f i).toVisitOrder,inferInstance,
    WireTag.family o.tag o.toVisitOrder (fun i => (f i).tag),
    o.scan.join (o.items.map fun i => (f i).scan),
    o.correct.join _ _ _ (fun i => (f i).correct)⟩

def masks [DecidableEq X] (e : Fin n ≃ X) : WireOrder (Finset X) :=
  raw ⟨_,(subsets_spec e).1,(subsets_spec e).2.1⟩ inferInstance (.masks e)

def active [DecidableEq X] (e : Fin n ≃ X) (r : ℕ) : WireOrder (Active X r) :=
  raw ⟨_,(Suffix.activeMasks_spec e r).1,(Suffix.activeMasks_spec e r).2.1⟩ inferInstance
    ((WireTag.masks e).restrict (fun s => s.card ≤ r))

def localSpace (x : WireOrder X) (y : WireOrder Y) (p : ℕ) :
    WireOrder (RowMap.LocalWork X Y p p) :=
  let z := masks (Equiv.refl (Fin p))
  (x.pairs z).append ((x.pairs empty).append
    ((y.pairs z).append (empty.append (y.pairs empty))))

def coefficients {U R T : Type} [Fintype U] [Fintype R] [DecidableEq U] [DecidableEq R]
    (ord : RowOrders U R) (cols : Fin n ≃ T) (a : R → U) (r p : ℕ) :
    WireOrder (CoeffWork a T r p) :=
  family (active ord.vars r) fun s =>
    localSpace (numbered ord.rows) (numbered (Suffix.childOrder ord.rows cols a s.val)) p

end WireOrder
end QLDPCEncoding.AdditiveFFT
