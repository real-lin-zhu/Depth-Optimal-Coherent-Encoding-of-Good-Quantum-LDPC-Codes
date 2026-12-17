import QLDPCEncoding.NodeStream

namespace QLDPCEncoding.AdditiveFFT.LayerStream
open FastLine.NumericRows
set_option maxHeartbeats 800000

def localClasses (w m L d k : ℕ) :=
  let P := Fin (10*L)
  let U := Fin (d-10*L)
  let cs := fun i : Degree P k =>
    classLayers (rowOrders (Equiv.refl P) (Equiv.refl U) i) m (10*L+1) (k-i.val)
  assembleOptions (DegreeCache.cache cs)
    (merge w (cardOrder (Equiv.refl P)) (cardOrder (Equiv.refl U)) k L (m := m)
      (keyLayout m (10*L) (d-10*L) k))

def node (w m L : ℕ) (t : Task) : Option (Counted (ConnectedNode t)) :=
  if h : 10*L ≤ t.dim then
    (localClasses w m L t.dim t.cap).map fun z =>
      let c := z.value
      let v := renameActive (splitVars t L h) t.cap
      let u := renameSet (splitVars t L h)
      let a := v.sumCongr (c.ports.entry.symm.sumCongr (Equiv.refl c.temp))
      let b := c.ports.exit.symm.sumCongr (u.sumCongr (Equiv.refl c.scratch))
      let hn := nodeKeys_spec m (10*L) (t.dim-10*L) t.cap
      let e := c.ports.index
      ⟨⟨c.ports.labels,c.ports.tasks,c.ports.stopped,
        ⟨_,hn.1.map e.injective,fun j =>
          List.mem_map.mpr ⟨e.symm j,hn.2 _,e.apply_symm_apply j⟩⟩,_,_,c.temps,c.extras,
        CNOT.embedLayers a.toEmbedding c.prepare,CNOT.embedLayers b.toEmbedding c.restore⟩,
        z.work + 4*(cost c.prepare+cost c.restore)*recordPrice w⟩
  else none

variable {m L : ℕ} {t : Task}

def nodeBudget (L : ℕ) (s : ConnectedNode t) :=
  classAccess L + 24*(cost s.prepare+cost s.restore)

theorem node_spec (w : ℕ) (hl : 1 ≤ L) (hd : t.dim ≤ w) {s : ConnectedNode t} (h : buildNode m L t = some s) :
    ∃ c, node w m L t = some ⟨s,c⟩ ∧ c ≤ nodeBudget L s * recordPrice w := by
  unfold buildNode at h
  split at h
  next ht =>
    obtain ⟨b,hb,rfl⟩ := Option.map_eq_some_iff.mp h
    have he : ∃ c, localClasses w m L t.dim t.cap = some ⟨b,c⟩ ∧
        c ≤ (classAccess L+20*(cost b.prepare+cost b.restore))*recordPrice w := by
      unfold nodeLayers at hb
      unfold localClasses
      dsimp only at hb ⊢
      unfold assembleOptions at hb ⊢
      split at hb
      next ok =>
        rw [dif_pos ok]
        cases hb
        let C := fun i => ((DegreeCache.cache (fun j : Degree (Fin (10*L)) t.cap =>
          classLayers (rowOrders (Equiv.refl (Fin (10*L))) (Equiv.refl (Fin (t.dim-10*L))) j)
            m (10*L+1) (t.cap-j.val))) i).get (ok i)
        obtain ⟨hv,hw⟩ := merge_spec w (cardOrder (Equiv.refl (Fin (10*L))))
          (cardOrder (Equiv.refl (Fin (t.dim-10*L)))) t.cap L
          (keyLayout m (10*L) (t.dim-10*L) t.cap) C (Fintype.card_fin _) hl
          (by rw [Fintype.card_fin];omega) (by rw [Fintype.card_fin];omega)
        let result := merge w (cardOrder (Equiv.refl (Fin (10*L))))
          (cardOrder (Equiv.refl (Fin (t.dim-10*L)))) t.cap L
          (keyLayout m (10*L) (t.dim-10*L) t.cap) C
        exact ⟨result.work,congrArg (fun a => some (⟨a,result.work⟩ : Counted _)) hv,hw⟩
      · contradiction
    obtain ⟨c,hc,hw⟩ := he
    unfold node
    rw [dif_pos ht,hc]
    refine ⟨_,rfl,?_⟩
    simp only [nodeBudget,cost,CNOT.embedLayers_depth,CNOT.embedLayers_gateCount] at hw ⊢
    apply (Nat.add_le_add_right hw _).trans
    rw [← add_mul]
    apply Nat.mul_le_mul_right
    omega
  · contradiction

end QLDPCEncoding.AdditiveFFT.LayerStream
