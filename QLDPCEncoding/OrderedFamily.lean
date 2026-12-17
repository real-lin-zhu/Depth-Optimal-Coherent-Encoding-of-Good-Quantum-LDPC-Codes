import QLDPCEncoding.Counted
import Mathlib.Data.List.Nodup

namespace QLDPCEncoding

/-- A list order visits each label exactly once, including when two
distinct tasks have identical dimensions and degree caps. -/
structure VisitOrder (I : Type) where
  items : List I
  unique : items.Nodup
  all : ∀ i, i ∈ items

namespace VisitOrder
variable {I : Type} {V : I → Type}

def join (xs : VisitOrder I) (ys : ∀ i, VisitOrder (V i)) :
    VisitOrder (Σ i, V i) where
  items := xs.items.flatMap fun i => (ys i).items.map (Sigma.mk i)
  unique := by
    apply List.nodup_flatMap.mpr
    constructor
    · intro i _
      exact (ys i).unique.map (fun _ _ h => eq_of_heq (Sigma.mk.inj h).2)
    · apply List.Pairwise.imp _ xs.unique
      intro i j hij x hx hy
      obtain ⟨a,_,ha⟩ := List.mem_map.mp hx
      obtain ⟨b,_,hb⟩ := List.mem_map.mp hy
      exact hij (Sigma.mk.inj (ha.trans hb.symm)).1
  all := by
    rintro ⟨i,j⟩
    exact List.mem_flatMap.mpr ⟨i,xs.all _,List.mem_map.mpr ⟨j,(ys i).all _,rfl⟩⟩

theorem join_map {T : Type} (xs : VisitOrder I) (ys : ∀ i, VisitOrder (V i))
    (f : (Σ i, V i) → T) :
    (xs.join ys).items.map f =
      xs.items.flatMap (fun i => (ys i).items.map (fun j => f ⟨i,j⟩)) := by
  simp only [join,List.map_flatMap,List.map_map,Function.comp_def]

end VisitOrder
end QLDPCEncoding
