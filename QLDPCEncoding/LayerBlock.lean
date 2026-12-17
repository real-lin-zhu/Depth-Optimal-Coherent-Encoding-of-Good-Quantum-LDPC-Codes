import QLDPCEncoding.EmbeddedLayers

namespace QLDPCEncoding

/-- A contiguous block of the actual circuit, with a one-to-one
translation between the emitted names and the occupied circuit wires. -/
def LayerBlock {X W : Type} (rows : List (List (X × X))) (start : ℕ)
    (layers : List (List (CNOT W))) : Prop :=
  ∃ (V : Type) (names : V ↪ X) (place : V ↪ W) (ls : List (List (CNOT V)))
      (before after : List (List (CNOT W))),
    before.length = start ∧
    ls.map (List.map fun g => (names g.control,names g.target)) = rows ∧
    layers = before ++ CNOT.embedLayers place ls ++ after

namespace LayerBlock
variable {X U W : Type} {rows : List (List (X × X))} {n : ℕ}
  {ls : List (List (CNOT U))}

theorem embed (h : LayerBlock rows n ls) (e : U ↪ W) :
    LayerBlock rows n (CNOT.embedLayers e ls) := by
  obtain ⟨V,f,g,L,a,b,ha,hr,rfl⟩ := h
  refine ⟨V,f,g.trans e,L,CNOT.embedLayers e a,CNOT.embedLayers e b,?_,hr,?_⟩
  · rw [CNOT.embedLayers_depth,ha]
  · simp only [CNOT.embedLayers,List.map_append,List.map_map,Function.comp_def]
    rfl

theorem append (h : LayerBlock rows n ls) (ys : List (List (CNOT U))) :
    LayerBlock rows n (ls ++ ys) := by
  obtain ⟨V,f,g,L,a,b,ha,hr,rfl⟩ := h
  exact ⟨V,f,g,L,a,b++ys,ha,hr,List.append_assoc _ _ _⟩

theorem prepend (h : LayerBlock rows n ls) (ys : List (List (CNOT U))) :
    LayerBlock rows (ys.length+n) (ys ++ ls) := by
  obtain ⟨V,f,g,L,a,b,ha,hr,rfl⟩ := h
  exact ⟨V,f,g,L,ys++a,b,by rw [List.length_append,ha],hr,by simp [List.append_assoc]⟩

theorem length_le (h : LayerBlock rows n ls) : n + rows.length ≤ ls.length := by
  obtain ⟨V,f,g,L,a,b,rfl,rfl,rfl⟩ := h
  rw [List.length_map,List.length_append,List.length_append,CNOT.embedLayers_depth]
  exact Nat.le_add_right _ _

end LayerBlock
end QLDPCEncoding
