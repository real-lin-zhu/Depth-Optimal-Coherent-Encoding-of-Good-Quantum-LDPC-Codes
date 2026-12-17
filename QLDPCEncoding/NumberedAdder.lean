import QLDPCEncoding.NumberedTransform

namespace QLDPCEncoding.TailEvaluation

variable {q : ℕ} (D : Finset (Finset (Fin q)))

def numberedPut :=
  ((selectMasks (fun s => s ∈ D)).map fun s => (s,s)).map (put D).gate

def numberedLayers :=
  CNOT.embedLayers (output D) (CNOT.reverseLayers (numberedTransform q)) ++
    [numberedPut D] ++ CNOT.embedLayers (output D) (numberedTransform q)

theorem numberedPut_spec :
    (numberedPut D).Pairwise CNOT.Disjoint ∧ (numberedPut D).length = D.card ∧
      ∀ x, CNOT.run (numberedPut D) x = CNOT.run ((put D).emit (BorrowedReadout.copy D)) x := by
  obtain ⟨hn,ha⟩ := selected (fun s => s ∈ D)
  obtain ⟨hv,hl,hr⟩ := (put D).permuted_matching (BorrowedReadout.copy D) (copyOrder _ hn ha)
  exact ⟨hv,hl.trans (by simp [BorrowedReadout.copy]),hr⟩

theorem numberedValid : CNOT.ValidLayers (numberedLayers D) := by
  have hv := (numberedTransform_spec q).1
  intro l h
  simp only [numberedLayers,List.mem_append,List.mem_singleton] at h
  rcases h with (h|rfl)|h
  · exact CNOT.embedLayers_valid _ (CNOT.reverseLayers_valid hv) _ h
  · exact (numberedPut_spec D).1
  · exact CNOT.embedLayers_valid _ hv _ h

theorem numberedRun (x : Bits D) (y : Bits (Finset (Fin q))) :
    CNOT.run (numberedLayers D).flatten (Sum.elim x y) = Sum.elim x (y + evaluation D x) := by
  simp only [numberedLayers,List.flatten_append,List.flatten_singleton,CNOT.run_append,onOutput,
    (numberedPut_spec D).2.2,putRun,CNOT.flatten_reverseLayers]
  have h := CNOT.run_reverse_run (numberedTransform q).flatten.reverse y
  rw [List.reverse_reverse] at h
  rw [← CNOT.linearRun_apply (numberedTransform q).flatten (_ + _),map_add,CNOT.linearRun_apply,
    CNOT.linearRun_apply,h,(numberedTransform_spec q).2.2.2,
    show CNOT.run (full (Fin q)).flatten (pad D x) = evaluation D x from funext (fullRun _)]

def numberedAdder : CleanAddition (evaluation D) Empty :=
  CleanAddition.ofTwoRegisters (numberedLayers D) (numberedValid D) (numberedRun D)

theorem numberedCost :
    (numberedAdder D).layers.length = 2*q+1 ∧
    (numberedAdder D).layers.flatten.length ≤ 2*(q*2^q)+D.card := by
  obtain ⟨g,d⟩ := CleanAddition.ofTwoRegisters_resources _ (numberedValid D) (numberedRun D)
  obtain ⟨_,hd,hg,_⟩ := numberedTransform_spec q
  unfold numberedAdder
  rw [g,d]
  simp only [numberedLayers,List.flatten_append,List.flatten_singleton,List.length_append,
    CNOT.embedLayers_gateCount,CNOT.flatten_reverseLayers,List.length_reverse,(numberedPut_spec D).2.1,
    CNOT.embedLayers_depth,List.length_singleton,hd]
  simp only [CNOT.reverseLayers,List.length_map,List.length_reverse,hd]
  omega

end QLDPCEncoding.TailEvaluation
