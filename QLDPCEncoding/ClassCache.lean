import QLDPCEncoding.ClassRun
import QLDPCEncoding.NodeAssembly

namespace QLDPCEncoding.AdditiveFFT.LayerStream

def paidClasses (w m L d k : ℕ) :=
  let P := Fin (10*L)
  let U := Fin (d-10*L)
  let cs := fun i : Degree P k =>
    runClass (rowOrders (Equiv.refl P) (Equiv.refl U) i) m (10*L+1) (k-i.val)
  assembleOptions (DegreeCache.cache cs) fun rows =>
    let z := merge w (cardOrder (Equiv.refl P)) (cardOrder (Equiv.refl U)) k L (m := m)
      (keyLayout m (10*L) (d-10*L) k) (fun i => (rows i).value)
    (⟨z,((List.finRange _).map fun i => (rows i).work).sum⟩ : Counted _)

theorem paidClasses_spec {t : Task} {m L : ℕ} {D : ℝ} (w : ℕ) (s : Transition t m L D) :
    ∃ z, paidClasses w m L t.dim t.cap = some z ∧
      localClasses w m L t.dim t.cap = some z.value ∧
      z.work ≤ ∑ i, (s.groups i).localWork := by
  have h (i : Degree (Fin (10*L)) t.cap) :
      let o := rowOrders (Equiv.refl (Fin (10*L))) (Equiv.refl (Fin (t.dim-10*L))) i
      ∃ c, runClass o m (10*L+1) (t.cap-i.val) = some c ∧
        classLayers o m (10*L+1) (t.cap-i.val) = some c.value ∧
        c.work ≤ (s.groups i).localWork := by
    dsimp only
    rw [← s.ordered]
    exact (s.groups i).run
  dsimp only at h
  choose c hc hv hw using h
  unfold paidClasses localClasses
  dsimp only
  rw [DegreeCache.cache_eq,DegreeCache.cache_eq,assembleOptions_eq _ _ _ hc,
    assembleOptions_eq _ _ (fun i => (c i).value) hv]
  refine ⟨_,rfl,rfl,?_⟩
  change ((List.finRange _).map fun i => (c i).work).sum ≤ _
  rw [← List.sum_toFinset (fun i => (c i).work) (List.nodup_finRange _)]
  exact (Finset.sum_le_sum (fun i _ => hw i)).trans
    (Finset.sum_le_sum_of_subset (Finset.subset_univ _))

end QLDPCEncoding.AdditiveFFT.LayerStream
