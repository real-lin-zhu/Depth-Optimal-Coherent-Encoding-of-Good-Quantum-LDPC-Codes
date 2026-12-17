import QLDPCEncoding.VariableOrder

namespace QLDPCEncoding.AdditiveFFT
open TailEvaluation

variable {d : ℕ} (r : ℕ)

abbrev LeafWire (d r : ℕ) := Active (Fin d) r ⊕ Finset (Fin d)

def injectLeaf (d r : ℕ) : GatePlacement (Active (Fin d) r) (Active (Fin d) r) (LeafWire d r) where
  control := ⟨Sum.inl,Sum.inl_injective⟩
  target := ⟨fun p => .inr p.val,fun _ _ h => Subtype.ext (Sum.inr.inj h)⟩
  separate _ _ := Sum.inl_ne_inr

def leafCopy (d r : ℕ) := localCopy (injectLeaf d r) (selectMasks (fun s => s.card ≤ r))

theorem leafCopy_spec (x : Bits (Active (Fin d) r)) (y : Bits (Finset (Fin d))) :
    CNOT.run (leafCopy d r) (Sum.elim x y) =
      Sum.elim x (y + fullCoeffs r x) := by
  rw [leafCopy,(localCopy_spec _ _ (selected _)).2.2]
  funext t
  cases t with
  | inl i => exact GatePlacement.run_emit_off_target _ _ _ _ fun _ => Sum.inr_ne_inl
  | inr s =>
    by_cases h : s.card ≤ r
    · have he := (injectLeaf d r).run_emit_target (BorrowedReadout.copy _)
        (Sum.elim x y) ⟨s,h⟩
      rw [BorrowedReadout.copy,Matching.linear_ofEquiv] at he
      simp only [Sum.elim_inr,Pi.add_apply,fullCoeffs,dif_pos h]
      exact he
    · rw [GatePlacement.run_emit_off_target _ _ _ _ (by
        intro v e; have he : v.val = s := Sum.inr.inj e; exact h (he ▸ v.property))]
      simp [fullCoeffs,h]

def leafOut (d r : ℕ) : Finset (Fin d) ↪ LeafWire d r := ⟨Sum.inr,Sum.inr_injective⟩

theorem leafOut_run (L : List (List (CNOT (Finset (Fin d)))))
    (x : Bits (Active (Fin d) r)) (y : Bits (Finset (Fin d))) :
    CNOT.run (CNOT.embedLayers (leafOut d r) L).flatten (Sum.elim x y) =
      Sum.elim x (CNOT.run L.flatten y) := by
  rw [CNOT.flatten_embedLayers]
  funext t
  cases t with
  | inl i => apply CNOT.run_embed_off; rintro ⟨b,h⟩; cases h
  | inr s => exact congrFun (CNOT.run_embed (leafOut d r) L.flatten (Sum.elim x y)) s

def leafLayers (d r : ℕ) :=
  CNOT.embedLayers (leafOut d r) (CNOT.reverseLayers (numberedTransform d)) ++
    [leafCopy d r] ++ CNOT.embedLayers (leafOut d r) (numberedTransform d)

theorem leafValid : CNOT.ValidLayers (leafLayers d r) := by
  have hv := (numberedTransform_spec d).1
  intro l h
  simp only [leafLayers,List.mem_append,List.mem_singleton] at h
  rcases h with (h|rfl)|h
  · exact CNOT.embedLayers_valid _ (CNOT.reverseLayers_valid hv) _ h
  · exact (localCopy_spec (injectLeaf d r) _ (selected _)).1
  · exact CNOT.embedLayers_valid _ hv _ h

theorem leafRun (x : Bits (Active (Fin d) r)) (y : Bits (Finset (Fin d))) :
    CNOT.run (leafLayers d r).flatten (Sum.elim x y) =
      Sum.elim x (y + eval (Fin d) r x) := by
  simp only [leafLayers,List.flatten_append,List.flatten_singleton,CNOT.run_append,
    leafOut_run,leafCopy_spec,CNOT.flatten_reverseLayers]
  have h := CNOT.run_reverse_run (numberedTransform d).flatten.reverse y
  rw [List.reverse_reverse] at h
  have ht : CNOT.run (full (Fin d)).flatten (fullCoeffs r x) = eval (Fin d) r x := by
    funext s
    rw [fullRun,evalFull]
  rw [← CNOT.linearRun_apply (numberedTransform d).flatten (_ + _),map_add,
    CNOT.linearRun_apply,CNOT.linearRun_apply,h,(numberedTransform_spec d).2.2.2,ht]

def leafAdder (d r : ℕ) : CleanAddition (eval (Fin d) r) Empty :=
  CleanAddition.ofTwoRegisters (leafLayers d r) (leafValid r) (leafRun r)

theorem leafCost :
    (leafAdder d r).layers.length = 2*d+1 ∧
    (leafAdder d r).layers.flatten.length ≤ 2*(d*2^d)+Fintype.card (Active (Fin d) r) := by
  obtain ⟨g,h⟩ := CleanAddition.ofTwoRegisters_resources _ (leafValid (d := d) r) (leafRun r)
  obtain ⟨_,hd,hg,_⟩ := numberedTransform_spec d
  have hc : (leafCopy d r).length = Fintype.card (Active (Fin d) r) :=
    (localCopy_spec (injectLeaf d r) _ (selected _)).2.1
  unfold leafAdder
  rw [g,h]
  simp only [leafLayers,List.flatten_append,List.flatten_singleton,List.length_append,
    CNOT.embedLayers_gateCount,CNOT.flatten_reverseLayers,List.length_reverse,hc,
    CNOT.embedLayers_depth,List.length_singleton,hd]
  simp only [CNOT.reverseLayers,List.length_map,List.length_reverse,hd]
  omega

def leafRename {U : Type} (order : Fin d ≃ U) :=
  ((renameActive order r).sumCongr
    ((renameSet order).sumCongr (Equiv.refl Empty))).toEmbedding

theorem directOn {U : Type} [Fintype U] [DecidableEq U] (order : Fin d ≃ U) :
    ∃ A : CleanAddition (eval U r) Empty,
      A.layers.length = 2 * Fintype.card U + 1 ∧
      A.layers.flatten.length ≤ 2 * (Fintype.card U * 2 ^ Fintype.card U) +
        Fintype.card (Active U r) ∧
      A.layers = CNOT.embedLayers (leafRename r order) (leafAdder d r).layers := by
  let i := renameActive order r
  let j := renameSet order
  have he : (LinearEquiv.funCongrLeft Bit Bit j.symm).toLinearMap.comp
      ((eval (Fin d) r).comp (LinearEquiv.funCongrLeft Bit Bit i).toLinearMap) = eval U r := by
    apply LinearMap.ext
    intro x
    funext s
    change eval (Fin d) r (x ∘ i) (j.symm s) = _
    rw [renameEval]
    exact congrArg (eval U r x) (j.apply_symm_apply _)
  rw [← he]
  obtain ⟨g,h⟩ := (leafAdder d r).reindex_resources i j
  obtain ⟨hd,hg⟩ := leafCost (d := d) r
  have hu : Fintype.card U = d := (Fintype.card_congr order).symm.trans (Fintype.card_fin _)
  refine ⟨(leafAdder d r).reindex i j,?_,?_,rfl⟩
  · rw [h,hd,hu]
  · rw [g,hu,← Fintype.card_congr i]
    exact hg

end QLDPCEncoding.AdditiveFFT
