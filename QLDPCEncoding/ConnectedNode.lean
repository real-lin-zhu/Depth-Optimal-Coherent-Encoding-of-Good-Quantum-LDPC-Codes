import QLDPCEncoding.NodeLayers
import QLDPCEncoding.NodeSchedule

namespace QLDPCEncoding.AdditiveFFT

structure ConnectedNode (t : Task) where
  labels : Index
  children : labels.carrier → Task
  stop : labels.carrier → Bool
  visit : VisitOrder labels.carrier
  temp : Type
  scratch : Type
  temps : WireOrder temp
  extras : WireOrder scratch
  prepare : List (List (CNOT (AdditionWires t.In (FamilyIn children) temp)))
  restore : List (List (CNOT (AdditionWires (FamilyOut children) t.Out scratch)))

def buildNode (m L : ℕ) (t : Task) : Option (ConnectedNode t) :=
  if h : 10*L ≤ t.dim then
    (nodeLayers m L t.dim t.cap).map fun c =>
      let v := renameActive (splitVars t L h) t.cap
      let u := renameSet (splitVars t L h)
      let a := v.sumCongr (c.ports.entry.symm.sumCongr (Equiv.refl c.temp))
      let b := c.ports.exit.symm.sumCongr (u.sumCongr (Equiv.refl c.scratch))
      let hn := nodeKeys_spec m (10*L) (t.dim-10*L) t.cap
      let e := c.ports.index
      ⟨c.ports.labels,c.ports.tasks,c.ports.stopped,
        ⟨_,hn.1.map e.injective,fun j =>
          List.mem_map.mpr ⟨e.symm j,hn.2 _,e.apply_symm_apply j⟩⟩,_,_,c.temps,c.extras,
        CNOT.embedLayers a.toEmbedding c.prepare,CNOT.embedLayers b.toEmbedding c.restore⟩
  else none

private theorem undoWork {X Y Z I O W : Type} (v : X ≃ I) (u : Y ≃ O) (w : Z ≃ W)
    (ls : List (List (CNOT (AdditionWires X Y Z)))) :
    CNOT.embedLayers ((Equiv.refl I).sumCongr ((Equiv.refl O).sumCongr w.symm)).toEmbedding
      (CNOT.embedLayers (v.sumCongr (u.sumCongr w)).toEmbedding ls) =
    CNOT.embedLayers (v.sumCongr (u.sumCongr (Equiv.refl Z))).toEmbedding ls := by
  let a := (Equiv.refl I).sumCongr ((Equiv.refl O).sumCongr w.symm)
  let b := v.sumCongr (u.sumCongr w)
  let c := v.sumCongr (u.sumCongr (Equiv.refl Z))
  have h : ∀ x, a (b x) = c x := by
    rintro (x | y | z) <;> simp [a,b,c]
  have he : CNOT.embed a.toEmbedding ∘ CNOT.embed b.toEmbedding =
      CNOT.embed c.toEmbedding := by
    funext g
    cases g
    simp [CNOT.embed,h]
  simp only [CNOT.embedLayers,List.map_map]
  congr 1
  funext l
  exact (List.map_map ..).trans (congrArg (fun f => l.map f) he)

variable {t : Task} {m L : ℕ} {D : ℝ}

def Transition.program (s : Transition t m L D)
    (a : WireOrder (PrepWork s.groups))
    (b : WireOrder (Σ i, (s.groups i).scratch.carrier))
    (v : PrepWork s.groups ≃ s.preWork.carrier)
    (u : (Σ i, (s.groups i).scratch.carrier) ≃ s.postWork.carrier) : ConnectedNode t :=
  ⟨s.labels,s.children,s.stop,s.visit,_,_,a,b,
    CNOT.embedLayers ((Equiv.refl _).sumCongr ((Equiv.refl _).sumCongr v.symm)).toEmbedding
      s.A.layers,
    CNOT.embedLayers ((Equiv.refl _).sumCongr ((Equiv.refl _).sumCongr u.symm)).toEmbedding
      s.B.layers⟩

theorem Transition.buildNode_spec (s : Transition t m L D) :
    ∃ a b v u, buildNode m L t = some (s.program a b v u) := by
  obtain ⟨v,_,ha⟩ := s.descent
  obtain ⟨u,hb⟩ := s.ascent
  obtain ⟨a,b,hn⟩ := s.nodeLayers_spec
  refine ⟨a,b,v,u,?_⟩
  rw [buildNode,dif_pos s.enough,hn,← s.connected]
  unfold Transition.program
  dsimp only at ha hb
  rw [ha,hb,undoWork,undoWork]
  rfl

end QLDPCEncoding.AdditiveFFT
