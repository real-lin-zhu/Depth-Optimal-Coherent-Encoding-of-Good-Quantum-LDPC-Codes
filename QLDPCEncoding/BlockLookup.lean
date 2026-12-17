import QLDPCEncoding.ResolveRows
import QLDPCEncoding.GateLookup

namespace QLDPCEncoding.BitListing

variable {X V : Type} {m : ℕ}

def blockSources (key : X → ℕ) (names : V ↪ X) (place : V ↪ Fin m) (vs : List V) :=
  vs.map fun v => (place v,key (names v))

def window (start depth : ℕ) (ls : List (List (CNOT (Fin m)))) :=
  ((ls.drop start).take depth).map (List.map pairs)

/-- Source records can arrive in any order. Neither their ordering nor
repeated queries change the gate order or layer boundaries. -/
theorem lookupPlaced (hm : 0 < m) (w : ℕ) (key : X ↪ ℕ)
    (names : V ↪ X) (place : V ↪ Fin m) (vs : List V) {limit : ℕ}
    (all : ∀ v, key (names v) < limit → v ∈ vs)
    (sources : List (Fin m × ℕ)) (hs : sources.Perm (blockSources key names place vs))
    (ls : List (List (CNOT V)))
    (bound : ∀ p ∈ (ls.map (List.map fun g => (names g.control,names g.target))).flatten,
      key p.1 < limit ∧ key p.2 < limit) :
    let rows := ls.map (List.map fun g => (names g.control,names g.target))
    let z := resolveRows w key sources rows
    z.value = some ((CNOT.embedLayers place ls).map (List.map pairs)) ∧
    z.work ≤ resolveBudget w rows.flatten.length rows.length sources.length := by
  classical
  let f : ℕ → Fin m := Function.extend (fun v => key (names v)) place (fun _ => ⟨0,hm⟩)
  have hf (v : V) : f (key (names v)) = place v :=
    (key.injective.comp names.injective).extend_apply _ _ v
  have hit (v : V) (hv : key (names v) < limit) : (f (key (names v)),key (names v)) ∈ sources := by
    rw [hf,hs.mem_iff]
    exact List.mem_map_of_mem (f := fun u => (place u,key (names u))) (all v hv)
  intro rows z
  obtain ⟨e,b⟩ := resolveRows_spec w key sources rows f (by
    intro y hy
    obtain ⟨v,_,rfl⟩ := List.mem_map.mp (hs.mem_iff.mp hy)
    exact (hf v).symm) (by
    intro p hp
    have h := bound p hp
    obtain ⟨l,hl,hp⟩ := List.mem_flatten.mp hp
    obtain ⟨l,_,rfl⟩ := List.mem_map.mp hl
    obtain ⟨g,_,rfl⟩ := List.mem_map.mp hp
    exact ⟨hit _ h.1,hit _ h.2⟩)
  refine ⟨e.trans ?_,b⟩
  simp only [rows,List.map_map,Function.comp_def,hf,CNOT.embedLayers]
  rfl

theorem lookupBlock (hm : 0 < m) (key : X ↪ ℕ)
    {rows : List (List (X × X))} {n : ℕ} {ls : List (List (CNOT (Fin m)))}
    (h : LayerBlock rows n ls) {limit : ℕ}
    (bound : ∀ p ∈ rows.flatten, key p.1 < limit ∧ key p.2 < limit) :
    ∃ table : List (Fin m × ℕ), table.length ≤ m ∧ (∀ r ∈ table, r.2 < limit) ∧
      ∀ w sources, List.Perm sources table →
        (resolveRows w key sources rows).value = some (window n rows.length ls) ∧
        (resolveRows w key sources rows).work ≤
          resolveBudget w rows.flatten.length rows.length sources.length := by
  classical
  obtain ⟨U,names,place,L,a,b,rfl,rfl,rfl⟩ := h
  let : Fintype U := Fintype.ofInjective place place.injective
  let vs := (Finset.univ : Finset U).toList.filter fun v => decide (key (names v) < limit)
  refine ⟨blockSources key names place vs,?_,?_,?_⟩
  · rw [blockSources,List.length_map]
    apply List.length_filter_le _ _ |>.trans
    simpa using Fintype.card_le_of_injective place place.injective
  · intro r hr
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hr
    exact of_decide_eq_true (List.mem_filter.mp hv).2
  intro w sources hs
  have e := lookupPlaced hm w key names place vs (limit := limit) (by simp [vs]) sources hs L bound
  unfold window
  rw [List.length_map,List.append_assoc,List.drop_append_length,
    ← CNOT.embedLayers_depth place L,List.take_append_length]
  simpa only [List.length_map,CNOT.embedLayers_depth] using e

end QLDPCEncoding.BitListing
