import QLDPCEncoding.BlockLookup

namespace QLDPCEncoding.BitListing

variable {X : Type} {m : ℕ}

def writePair (p : Fin m × Fin m) :=
  concatWithWork (wire (Equiv.refl _) p.1) (wire (Equiv.refl _) p.2)

def outputRows (w : ℕ) (key : X → ℕ) (sources : List (Fin m × ℕ))
    (rows : List (List (X × X))) : Counted (Option (List Bool)) := do
  let rs ← resolveRows w key sources rows
  match rs with
  | none => return none
  | some ls => return some (← layered writePair ls)

def outputBudget (w m gates depth wires : ℕ) :=
  resolveBudget w gates depth wires + 26*(1+2*depth+gates*(1+2*Nat.clog 2 m))

theorem outputBlock (hm : 0 < m) (key : X ↪ ℕ)
    {rows : List (List (X × X))} {n : ℕ} {ls : List (List (CNOT (Fin m)))}
    (h : LayerBlock rows n ls) {limit : ℕ}
    (bound : ∀ p ∈ rows.flatten, key p.1 < limit ∧ key p.2 < limit) :
    ∃ table : List (Fin m × ℕ), table.length ≤ m ∧ (∀ r ∈ table, r.2 < limit) ∧
      ∀ w sources, List.Perm sources table →
        (outputRows w key sources rows).value =
          some (layered (gate (Equiv.refl _)) ((ls.drop n).take rows.length)).value ∧
        (outputRows w key sources rows).work ≤
          outputBudget w m rows.flatten.length rows.length sources.length := by
  obtain ⟨table,ht,hlt,hget⟩ := lookupBlock hm key h bound
  refine ⟨table,ht,hlt,?_⟩
  intro w sources hp
  obtain ⟨he,hb⟩ := hget w sources hp
  simp only [outputRows,Counted.bind_value,Counted.bind_work,he,Counted.pure_value,
    Counted.pure_work,Nat.add_zero]
  obtain ⟨U,f,e,L,a,b,rfl,rfl,rfl⟩ := h
  unfold window
  simp only [List.length_map,List.append_assoc,List.drop_append_length]
  have take : (CNOT.embedLayers e L ++ b).take L.length = CNOT.embedLayers e L := by
    rw [← CNOT.embedLayers_depth e L,List.take_append_length]
  rw [take]
  constructor
  · simp only [layered,listWithWork_value,list,List.flatMap_map,Function.comp_def]
    rfl
  · rw [List.length_map] at hb
    unfold outputBudget
    apply Nat.add_le_add hb
    have hw := layered_work (writePair (m := m)) (2*Nat.clog 2 m) 10
      (by intro g; simp [writePair,wire_width,two_mul])
      (fun g => concatWithWork_work_le _ _ 1 (by simp [wire_width]; exact Nat.le_succ _)
        (by simp [wire_width]; exact Nat.le_succ _))
      ((CNOT.embedLayers e L).map (List.map pairs))
    simp only [List.length_map,← List.map_flatten,CNOT.embedLayers_depth,
      CNOT.embedLayers_gateCount] at hw ⊢
    exact hw

end QLDPCEncoding.BitListing
