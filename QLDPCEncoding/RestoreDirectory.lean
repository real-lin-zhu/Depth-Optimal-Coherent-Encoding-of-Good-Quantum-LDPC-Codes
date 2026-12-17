import QLDPCEncoding.TreeDirectory

namespace QLDPCEncoding.AdditiveFFT
open WireOrder
variable {U R : Type} [Fintype U] [Fintype R] [DecidableEq U] [DecidableEq R]
  {m p r L : ℕ}

theorem maskPairCost {n : ℕ} {X : Type} (e : Fin (Fintype.card U) ≃ U) (v : Fin n ≃ X) :
    let z := (masks e).pairs (numbered v)
    z.visits ≤ (8+7*2^Fintype.card U)+7*z.size := by
  obtain ⟨hx,ex⟩ := masks_cost e
  obtain ⟨hy,ey⟩ := numbered_cost v
  simp only [pairs_visits,hx,hy,pairs_size,ex,ey]
  have := Nat.le_mul_of_pos_left n (Nat.one_le_two_pow (n := Fintype.card U))
  omega

theorem classRestoreCost {ord : RowOrders U R} {c : ClassLayers U R m r}
    (h : classLayers ord m p r = some c) :
    c.extras.visits ≤ (8+7*2^Fintype.card U)+7*c.extras.size := by
  unfold classLayers at h
  split at h
  · cases h
    change 1 ≤ (8+7*2^Fintype.card U)+7*0
    omega
  split at h
  · unfold fieldClass at h
    split at h
    · cases h
      exact maskPairCost _ _
    · contradiction
  · contradiction

private theorem groupedRestoreCost {n d u : ℕ} {T : Fin n → Type}
    (f : ∀ i, WireOrder (T i))
    (h : ∀ i, (f i).visits ≤ (8+7*2^u)+7*(f i).size)
    (hn : n*2^u ≤ 2^d) :
    let z := family (numbered (Equiv.refl (Fin n))) f
    z.visits ≤ 13+28*2^d+19*z.size := by
  have hv := family_bound (numbered (Equiv.refl (Fin n))) f h
  obtain ⟨hx,hy⟩ := numbered_cost (Equiv.refl (Fin n))
  rw [hx,hy,add_mul,mul_assoc 7,mul_comm (2^u)] at hv
  have := (Nat.le_mul_of_pos_right n Nat.one_le_two_pow).trans hn
  dsimp only
  omega

set_option maxHeartbeats 800000 in
theorem nodeRestoreCost {t : Task} {c : ConnectedNode t} (h : buildNode m L t = some c) :
    c.extras.visits ≤ 13+28*2^t.dim+19*c.extras.size := by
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
      have hs (i : Degree P t.cap) := classRestoreCost (Option.some_get (ok i)).symm
      refine groupedRestoreCost _ hs ?_
      rw [Fintype.card_fin,Fintype.card_fin]
      apply le_trans (b := 2^(10*L)*2^(t.dim-10*L))
      · exact Nat.mul_le_mul_right _ ((Nat.succ_le_succ (min_le_left _ _)).trans
          (Nat.lt_two_pow_self (n := 10*L)))
      rw [← pow_add,Nat.add_sub_of_le ht]
    · contradiction
  · contradiction

end QLDPCEncoding.AdditiveFFT
