import QLDPCEncoding.CoefficientDirectory
import QLDPCEncoding.ConnectedNode

namespace QLDPCEncoding.AdditiveFFT
open WireOrder

variable {U R : Type} [Fintype U] [Fintype R] [DecidableEq U] [DecidableEq R]
  {m p r L : ℕ}

theorem classDirectory {ord : RowOrders U R} {c : ClassLayers U R m r}
    (h : classLayers ord m p r = some c) :
    c.temps.visits ≤ 13+125*c.temps.size := by
  unfold classLayers at h
  split at h
  · cases h
    exact (by decide : WireOrder.empty.visits ≤ 13+125*WireOrder.empty.size)
  split at h
  next hr =>
    unfold fieldClass at h
    split at h
    · cases h
      exact coefficient_cost ord _ _ r p hr.2
    · contradiction
  · contradiction

private theorem assembleCost {n : ℕ} {T : Fin n → Type} (f : ∀ i, WireOrder (T i))
    (h : ∀ i, (f i).visits ≤ 13+125*(f i).size) (hn : n ≤ 10*L+1) :
    let w := family (numbered (Equiv.refl (Fin n))) f
    w.visits ≤ 40+260*L+137*w.size := by
  have hv := family_bound (numbered (Equiv.refl (Fin n))) f h
  obtain ⟨hx,hy⟩ := numbered_cost (Equiv.refl (Fin n))
  rw [hx,hy] at hv
  dsimp only
  omega

set_option maxHeartbeats 800000 in
theorem nodeDirectory {t : Task} {c : ConnectedNode t}
    (h : buildNode m L t = some c) :
    c.temps.visits ≤ 40+260*L+137*c.temps.size := by
  unfold buildNode at h
  split at h
  next ht =>
    unfold nodeLayers at h
    dsimp only at h
    rw [DegreeCache.cache_eq] at h
    unfold assembleOptions at h
    split at h
    next ok =>
      cases h
      let P := Fin (10*L)
      have hs (i : Degree P t.cap) := classDirectory (Option.some_get (ok i)).symm
      exact assembleCost _ hs (by rw [Fintype.card_fin]; omega)
    · contradiction
  · contradiction

end QLDPCEncoding.AdditiveFFT
