import QLDPCEncoding.DensePlacement

namespace QLDPCEncoding.BitListing
variable {n : ℕ} {X W : Type}

theorem denseOutput (hn : 0 < n) (key : X ↪ ℕ) (w : ℕ)
    {rows : List (List (X × X))} {start : ℕ} {ls : List (List (CNOT W))}
    (h : LayerBlock rows start ls) (addr : W ≃ Fin n)
    (ks : List ℕ) (hu : ks.Nodup) (hall : ∀ k, k ∈ ks ↔ k ∈ keysOf key rows) :
    ks.length ≤ n ∧ ∃ e : W ≃ Fin n,
      let out := outputRows w key (denseTable hn ks) rows
      out.value = some (layered (gate (Equiv.refl _))
        (((CNOT.embedLayers e.toEmbedding ls).drop start).take rows.length)).value ∧
      out.work ≤ outputBudget w n rows.flatten.length rows.length ks.length := by
  obtain ⟨hl,e,matchRows⟩ := densePlacement hn key h addr ks hu hall
  obtain ⟨hv,hb⟩ := denseLookup hn w key rows ks hu hall
  refine ⟨hl,e,?_⟩
  simp only [outputRows,Counted.bind_value,Counted.bind_work,hv,Counted.pure_value,
    Counted.pure_work,Nat.add_zero]
  constructor
  · dsimp only at matchRows
    rw [matchRows]
    simp only [window,layered,listWithWork_value,list,List.flatMap_map,Function.comp_def]
    rfl
  · unfold outputBudget
    apply Nat.add_le_add hb
    let f := fun x => bounded hn (ks.idxOf (key x))
    have hw := layered_work (writePair (m := n)) (2*Nat.clog 2 n) 10
      (by intro g; simp [writePair,wire_width,two_mul])
      (fun g => concatWithWork_work_le _ _ 1 (by simp [wire_width]; exact Nat.le_succ _)
        (by simp [wire_width]; exact Nat.le_succ _))
      (rows.map (List.map fun p => (f p.1,f p.2)))
    simpa only [List.length_map,← List.map_flatten] using hw

end QLDPCEncoding.BitListing
