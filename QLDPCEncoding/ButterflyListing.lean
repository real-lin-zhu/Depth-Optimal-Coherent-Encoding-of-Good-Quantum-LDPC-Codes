import QLDPCEncoding.NumberedTransform
import QLDPCEncoding.ButterflyCircuit

namespace QLDPCEncoding.ButterflyCircuit

variable {I B : Type} [AddCommGroup I] (bs : List B) (is : List I)
  (M : B → Matrix I I Bit)

def diagEdges (k : I) : List ((B × I) × (B × I)) :=
  ((bs ×ˢ is).filter (fun p => decide (M p.1 p.2 (p.2+k) ≠ 0))).map
    (fun p => (p,p.1,p.2+k))

def orderedLayers : List (List (CNOT (Wire B I))) :=
  is.map (fun k => (diagEdges bs is M k).map first.gate) ++
    [((bs ×ˢ is).map fun p => (p,p)).map second.gate]

variable [Fintype I] [DecidableEq I] [Fintype B] [DecidableEq B]
    (hb : bs.Nodup) (hi : is.Nodup) (ha : ∀ b, b ∈ bs) (hu : ∀ i, i ∈ is)
include hb hi ha hu

omit [DecidableEq I] [DecidableEq B] in
theorem diag_perm (k : I) :
    (diagEdges bs is M k).Perm (diagonal M k).edges.toList := by
  have hn : (diagEdges bs is M k).Nodup :=
    ((hb.product hi).filter _).map (fun _ _ e => congrArg Prod.fst e)
  rw [List.perm_ext_iff_of_nodup hn (Finset.nodup_toList _)]
  intro p
  simp [diagEdges,diagonal,ha,hu]
  rfl

theorem ordered_spec :
    let L := orderedLayers bs is M
    CNOT.ValidLayers L ∧ L.length = Fintype.card I+1 ∧
    L.flatten.length ≤ (Fintype.card I+1)*(Fintype.card B*Fintype.card I) ∧
    ∀ v, CNOT.run L.flatten v = CNOT.run (circuit M).flatten v := by
  have hp : is.Perm Finset.univ.toList :=
    (List.perm_ext_iff_of_nodup hi (Finset.nodup_toList _)).mpr (by simp [hu])
  have hc := TailEvaluation.copyOrder (bs ×ˢ is) (hb.product hi)
    (by intro p; exact List.mem_product.mpr ⟨ha _,hu _⟩)
  have hd := diag_perm bs is M hb hi ha hu
  have hf : (is.flatMap (diagEdges bs is M)).Perm
      ((Finset.univ : Finset I).toList.flatMap fun k => (diagonal M k).edges.toList) :=
    hp.flatMap fun k _ => hd k
  have hs := resources M
  let T := is.map (fun k => (diagEdges bs is M k).map first.gate)
  let E := first.emitLayers (sweep M)
  have ht : T.flatten = (is.flatMap (diagEdges bs is M)).map first.gate := by
    simp only [T,List.flatMap_def,List.map_flatten,List.map_map,Function.comp_def]
  have he : E.flatten = ((Finset.univ : Finset I).toList.flatMap
      fun k => (diagonal M k).edges.toList).map first.gate := by
    simp only [E,GatePlacement.emitLayers,sweep,List.map_map,Function.comp_def,
      GatePlacement.emit,List.flatMap_def,List.map_flatten,List.map_map,Function.comp_def]
  obtain ⟨hv,hl,hr⟩ := second.permuted_matching (BorrowedReadout.copy (B × I)) hc
  intro L
  refine ⟨?_,?_,?_,?_⟩
  · intro l h
    rcases List.mem_append.mp h with h|h
    · obtain ⟨k,_,rfl⟩ := List.mem_map.mp h
      exact (first.permuted_matching _ (hd k)).1
    · rw [List.mem_singleton.mp h]
      exact hv
  · simp [L,orderedLayers,hp.length_eq]
  · apply le_trans _ hs.2.2
    simp only [L,orderedLayers,circuit,List.flatten_append,List.flatten_singleton,
      List.length_append,hl,GatePlacement.length_emit]
    exact Nat.add_le_add_right (((congrArg List.length ht).trans ((hf.map first.gate).length_eq.trans
      (congrArg List.length he.symm))).le) _
  · intro v
    simp only [L,orderedLayers,circuit,List.flatten_append,List.flatten_singleton,CNOT.run_append,hr]
    congr 1
    rw [show _ = _ from ht,show _ = _ from he]
    exact first.permuted_action hf v

end QLDPCEncoding.ButterflyCircuit
