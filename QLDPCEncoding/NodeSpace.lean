import QLDPCEncoding.TagSpace

namespace QLDPCEncoding.AdditiveFFT
open WireOrder

variable {U R : Type} [Fintype U] [Fintype R] [DecidableEq U] [DecidableEq R]
  {m p r L d k : ℕ}

theorem classSpace {ord : RowOrders U R} {c : ClassLayers U R m r}
    (h : classLayers ord m p r = some c) :
    c.temps.Fits (2^Fintype.card U) ∧ c.extras.Fits (2^Fintype.card U) := by
  unfold classLayers at h
  split at h
  · cases h
    exact ⟨fitsEmpty,fitsEmpty⟩
  split at h
  · unfold fieldClass at h
    split at h
    · cases h
      constructor
      · apply Fits.mono (fitsFamily (active ord.vars r) _ (fun _ =>
          denseLocal (denseNumbered _) (denseNumbered _) p))
        rw [mul_one]
        exact le_rfl
      · exact (densePairs (denseMasks _) (denseNumbered _)).mono Nat.one_le_two_pow
    · contradiction
  · contradiction

set_option maxHeartbeats 800000 in
theorem nodeSpace {t : Task} {c : ConnectedNode t}
    (h : buildNode m L t = some c) :
    c.temps.Fits (2^t.dim) ∧ c.extras.Fits (2^t.dim) := by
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
      let U := Fin (t.dim-10*L)
      let o := numbered (Equiv.refl (Degree P t.cap))
      have hb : o.tag.bound * 2^Fintype.card U ≤ 2^t.dim := by
        change (min (Fintype.card (Fin (10*L))) t.cap + 1) *
          2^Fintype.card (Fin (t.dim-10*L)) ≤ _
        rw [Fintype.card_fin,Fintype.card_fin]
        apply le_trans (b := 2^(10*L)*2^(t.dim-10*L))
        · exact Nat.mul_le_mul_right _ ((Nat.succ_le_succ (min_le_left _ _)).trans
            (Nat.lt_two_pow_self (n := 10*L)))
        rw [← pow_add,Nat.add_sub_of_le ht]
      have hs (i : Degree P t.cap) := classSpace (Option.some_get (ok i)).symm
      exact ⟨(fitsFamily o _ (fun i => (hs i).1)).mono hb,
        (fitsFamily o _ (fun i => (hs i).2)).mono hb⟩
    · contradiction
  · contradiction

end QLDPCEncoding.AdditiveFFT
