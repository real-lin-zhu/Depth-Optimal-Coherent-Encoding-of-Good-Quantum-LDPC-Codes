import QLDPCEncoding.PackedInterval

namespace QLDPCEncoding.AdditiveFFT
open PrefixAllocation

variable {K : Type} [DecidableEq K] {t : K → Task}

def batchOrder (l : List K) (h : l.Nodup) : VisitOrder l.toFinset := by
  let ks : List l.toFinset := l.attachWith (fun i => i ∈ l.toFinset)
    (fun _ h => List.mem_toFinset.mpr h)
  have he : ks.map Subtype.val = l := by simp [ks]
  refine ⟨ks,List.Nodup.of_map Subtype.val (he.symm ▸ h),?_⟩
  intro i
  have hi := List.mem_toFinset.mp i.property
  obtain ⟨j,hj,hij⟩ := List.mem_map.mp (show i.val ∈ ks.map Subtype.val by rwa [he])
  exact (Subtype.ext hij : j = i) ▸ hj

private theorem order_ext {o p : VisitOrder K} (h : o.items = p.items) : o = p := by
  cases o
  cases p
  congr

theorem batchOrder_unique (l : List K) (o : VisitOrder l.toFinset)
    (he : o.items.map Subtype.val = l) :
    ∃ h : l.Nodup, batchOrder l h = o := by
  have h : l.Nodup := he ▸ o.unique.map (Subtype.val_injective (p := fun i => i ∈ l.toFinset))
  refine ⟨h,?_⟩
  have a : (batchOrder l h).items.map Subtype.val = l := by simp [batchOrder]
  have b : (batchOrder l h).items = o.items :=
    List.map_injective_iff.mpr Subtype.val_injective (a.trans he.symm)
  exact order_ext b

abbrev BatchInputs (W : ∀ i, CompiledTree (t i)) :=
  ∀ i, ReturnPass (t i).Out (W i).postBank.index.carrier

abbrev PlacedWire (W : ∀ i, CompiledTree (t i)) (ps : BatchInputs W) (q : ℕ) :=
  TableStep.Memory (fun i => (ps i).1) (fun i => (t i).Out) ⊕ Fin (3*q)

def placeRow (W : ∀ i, CompiledTree (t i)) (ps : BatchInputs W)
    (q depth : ℕ) (l : List K) :
    Option (List (List (CNOT (PlacedWire W ps q)))) :=
  if h : l.Nodup then
    let o := batchOrder l h
    let f := fun i : l.toFinset => W i.val
    let sizes := fun i : l.toFinset => Fintype.card (f i).postBank.index.carrier
    if ht : total sizes o.items ≤ 3*q then
      let p := parallelReturn o (fun i => ps i.val) depth
      let ls := p.2.publish (outputOrder o (fun i => t i.val))
      let u := reserve sizes (fun i => (f i).postBank.address) o.items o.all ht
      let e := TableStep.includeRows (X := fun i => (ps i).1) (Y := fun i => (t i).Out) l
      some (CNOT.embedLayers (TableStep.layout e u) ls)
    else none
  else none

def placeInterval (W : ∀ i, CompiledTree (t i)) (ps : BatchInputs W)
    (q depth : ℕ) : List (List K) → Option (List (List (CNOT (PlacedWire W ps q))))
  | [] => some []
  | l::ls => Option.map₂ (· ++ ·) (placeRow W ps q depth l) (placeInterval W ps q depth ls)

end QLDPCEncoding.AdditiveFFT
