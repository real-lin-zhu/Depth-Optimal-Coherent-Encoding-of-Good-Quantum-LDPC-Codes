import QLDPCEncoding.TaskTransition
import QLDPCEncoding.OrderedFamily

namespace QLDPCEncoding.AdditiveFFT

theorem nodeKeys_spec (m p u k : ℕ) :
    (nodeKeys m p u k).Nodup ∧ ∀ j, j ∈ nodeKeys m p u k := by
  unfold nodeKeys
  constructor
  · apply List.nodup_flatMap.mpr
    constructor
    · intro i _
      apply List.Nodup.map (fun x y e => eq_of_heq (Sigma.mk.inj e).2)
      refine List.nodup_append.mpr ⟨(List.nodup_finRange _).map Sum.inl_injective,
        (List.nodup_finRange _).map Sum.inr_injective,?_⟩
      intro x hx y hy e
      obtain ⟨_,_,rfl⟩ := List.mem_map.mp hx
      obtain ⟨_,_,rfl⟩ := List.mem_map.mp hy
      cases e
    · apply List.Pairwise.imp _ (List.nodup_finRange _)
      intro i j hij x hx hy
      obtain ⟨a,_,ha⟩ := List.mem_map.mp hx
      obtain ⟨b,_,hb⟩ := List.mem_map.mp hy
      exact hij (Sigma.mk.inj (ha.trans hb.symm)).1
  · rintro ⟨i,j⟩
    apply List.mem_flatMap.mpr
    refine ⟨i,List.mem_finRange _,List.mem_map.mpr ⟨j,?_,rfl⟩⟩
    cases j <;> simp

def nodeSchedule (m L dim cap : ℕ) : List TaskCode :=
  (nodeKeys m (10*L) (dim-10*L) cap).map nodeCode

noncomputable section
variable {m L : ℕ} {D : ℝ} {t : Task}

def Transition.visit (s : Transition t m L D) : VisitOrder s.labels.carrier :=
  let e := s.indices
  let h := nodeKeys_spec m (10*L) (t.dim-10*L) t.cap
  ⟨_,h.1.map e.injective,fun j =>
    List.mem_map.mpr ⟨e.symm j,h.2 _,e.apply_symm_apply j⟩⟩

theorem Transition.schedule (s : Transition t m L D) :
    s.visit.items.map (fun j => taskCode (s.children j) (s.stop j)) =
      nodeSchedule m L t.dim t.cap := by
  simp only [visit,List.map_map]
  exact List.map_congr_left fun i _ => s.numbering i

end
end QLDPCEncoding.AdditiveFFT
