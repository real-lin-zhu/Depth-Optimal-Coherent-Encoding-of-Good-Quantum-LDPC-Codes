import QLDPCEncoding.GeneratedBranches

namespace QLDPCEncoding.FastLine
open AdditiveFFT TailProjection

variable {I G : Type} [Group G] (o : VisitOrder G)

def termEdges (t : TranslationTerm I I G) :=
  o.items.map (fun g => ((t.destination,t.shift*g),(t.source,g)))

def termLayer (t : TranslationTerm I I G) :=
  (termEdges o t).map (copyPlacement (I × G)).gate

def sparseRows (ts : List (TranslationTerm I I G)) : TailImage (I × G) :=
  let e := (Equiv.refl (I × G)).sumCongr (Equiv.sumEmpty (I × G) Empty).symm
  ⟨.empty,CNOT.embedLayers e.toEmbedding (ts.map (termLayer o))⟩

variable [Fintype I] [DecidableEq I] [Fintype G] [DecidableEq G]

omit [Fintype I] in
theorem termLayer_spec (t : TranslationTerm I I G) :
    (termLayer o t).Pairwise CNOT.Disjoint ∧
    (termLayer o t).length = Fintype.card G ∧
    ∀ x, CNOT.run (termLayer o t) x =
      CNOT.run ((copyPlacement _).emit t.matching) x := by
  have p : (termEdges o t).Perm t.matching.edges.toList := by
    apply (List.perm_ext_iff_of_nodup
      (o.unique.map (fun _ _ h => congrArg (fun p : (I × G) × (I × G) => p.2.2) h))
      t.matching.edges.nodup_toList).mpr
    intro x
    simp [TranslationTerm.matching,o.all]
    rfl
  obtain ⟨v,g,h⟩ := (copyPlacement _).permuted_matching _ p
  exact ⟨v,g.trans t.matching_card,h⟩

theorem sparseRows_spec (M : Matrix I I (MonoidAlgebra Bit G))
    (ts : List (TranslationTerm I I G)) (ht : ts.Perm (translationTerms M)) :
    Issued (sparseRows o ts) (regularLine M) (sparseCost M) := by
  let l := ts.map (termLayer o)
  let place := copyPlacement (I × G)
  have hv : CNOT.ValidLayers l := by
    intro k hk
    obtain ⟨t,_,rfl⟩ := List.mem_map.mp hk
    exact (termLayer_spec o t).1
  have hr (xs : List (TranslationTerm I I G)) (x : Bits ((I × G) ⊕ (I × G))) :
      CNOT.run (xs.map (termLayer o)).flatten x =
        CNOT.run (place.emitLayers (translationLayers xs)).flatten x := by
    induction xs generalizing x with
    | nil => rfl
    | cons t ts ih =>
      simp only [List.map_cons,GatePlacement.emitLayers,translationLayers,List.flatten_cons,
        CNOT.run_append,(termLayer_spec o t).2.2]
      exact ih _
  have hl : (translationLayers ts).linear = regularLine M := by
    rw [translationLayers_regularLine,(ht.map TranslationTerm.matrix).sum_eq,
      sum_translationTerms_matrix]
  have run (x y : Bits (I × G)) : CNOT.run l.flatten (Sum.elim x y) =
      Sum.elim x (y + regularLine M x) := by
    rw [show l = _ from rfl,hr]
    funext p
    cases p with
    | inl i => exact place.run_emitLayers_off _ _ _ fun _ => Sum.inr_ne_inl
    | inr i =>
      change CNOT.run _ _ (place.target i) = _
      rw [place.run_emitLayers_target,hl]
      rfl
  have hg (xs : List (TranslationTerm I I G)) :
      (xs.map (termLayer o)).flatten.length = xs.length * Fintype.card G := by
    induction xs with
    | nil => simp
    | cons t ts ih =>
      rw [List.map_cons,List.flatten_cons,List.length_append,(termLayer_spec o t).2.1,ih,
        List.length_cons,Nat.succ_mul,add_comm]
  obtain ⟨g,d⟩ := CleanAddition.ofTwoRegisters_resources (T := regularLine M) l hv run
  refine ⟨CleanAddition.ofTwoRegisters l hv run,rfl,g.le.trans ?_,d.le.trans ?_,le_rfl⟩
  · exact (hg ts).le.trans_eq (congrArg (· * Fintype.card G) ht.length_eq)
  · exact (List.length_map ..).le.trans_eq ht.length_eq

end QLDPCEncoding.FastLine
