import QLDPCEncoding.SupportOrder

namespace QLDPCEncoding.AdditiveFFT
open TailEvaluation

variable {I : Type} [Fintype I] [DecidableEq I] {m : ℕ}
    (order : Fin m ≃ I) (E : Finset (Finset I))

def smallRows :=
  let f := prefixLayers (cardOrder order)
  CNOT.embedLayers (output E) (CNOT.reverseLayers f) ++
    [localCopy (put E) (supportOrder order E).items] ++ CNOT.embedLayers (output E) f

def smallLayers :=
  let e := ((Equiv.refl (↥E)).sumCongr (Equiv.sumEmpty (Finset I) Empty).symm).toEmbedding
  CNOT.embedLayers e (smallRows order E)

theorem smallLayers_spec :
    ∃ A : CleanAddition (evaluation E) Empty,
      A.layers.length = 2*m+1 ∧ A.layers.flatten.length ≤ 2*(m*2^m)+E.card ∧
      A.layers = smallLayers order E := by
  let o := supportOrder order E
  let f := prefixLayers (cardOrder order)
  have hi : Fintype.card I = m := (Fintype.card_congr order.symm).trans (Fintype.card_fin _)
  obtain ⟨hv,hd,hg,_⟩ := numberedTransform_spec (Fintype.card I)
  have vf : CNOT.ValidLayers f := CNOT.embedLayers_valid _ hv
  have df : f.length = m := (CNOT.embedLayers_depth _ _).trans (hd.trans hi)
  have gf : f.flatten.length ≤ m*2^m :=
    (CNOT.embedLayers_gateCount _ _).le.trans (hg.trans_eq (by rw [hi]))
  obtain ⟨vc,dc,rc⟩ := localCopy_spec (put E) o.items ⟨o.unique,o.all⟩
  rw [Fintype.card_coe] at dc
  have valid : CNOT.ValidLayers (smallRows order E) := by
    intro l h
    simp only [smallRows,List.mem_append,List.mem_singleton] at h
    rcases h with (h|rfl)|h
    · exact CNOT.embedLayers_valid _ (CNOT.reverseLayers_valid vf) _ h
    · exact vc
    · exact CNOT.embedLayers_valid _ vf _ h
  have hr (x : Bits E) (y : Bits (Finset I)) :
      CNOT.run (smallRows order E).flatten (Sum.elim x y) =
        Sum.elim x (y + evaluation E x) := by
    have hf : CNOT.run f.flatten (pad E x) = evaluation E x :=
      funext (prefixRun (cardOrder order) _)
    simp only [smallRows,← show o = supportOrder order E from rfl,← show f = prefixLayers
      (cardOrder order) from rfl,List.flatten_append,List.flatten_singleton,CNOT.run_append,
      onOutput,rc,putRun,CNOT.flatten_reverseLayers]
    have h := CNOT.run_reverse_run f.flatten.reverse y
    rw [List.reverse_reverse] at h
    rw [← CNOT.linearRun_apply f.flatten (_ + _),map_add,CNOT.linearRun_apply,
      CNOT.linearRun_apply,h,hf]
  obtain ⟨g,d⟩ := CleanAddition.ofTwoRegisters_resources (smallRows order E) valid hr
  refine ⟨CleanAddition.ofTwoRegisters _ valid hr,?_,?_,rfl⟩
  · rw [d]
    simp only [smallRows,List.length_append,CNOT.embedLayers_depth,List.length_singleton,
      CNOT.reverseLayers,List.length_map,List.length_reverse]
    unfold f at df
    omega
  · rw [g]
    simp only [smallRows,List.flatten_append,List.flatten_singleton,List.length_append,
      CNOT.embedLayers_gateCount,CNOT.flatten_reverseLayers,List.length_reverse]
    unfold f at gf
    unfold o at dc
    omega

end QLDPCEncoding.AdditiveFFT
