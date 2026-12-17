import QLDPCEncoding.ScratchWords
import QLDPCEncoding.TreeDirectory

namespace QLDPCEncoding.AdditiveFFT
open WireOrder

variable {U R : Type} [Fintype U] [Fintype R] [DecidableEq U] [DecidableEq R]
  {m p r L : ℕ} {t : Task}

theorem classScratchWords {ord : RowOrders U R} {c : ClassLayers U R m r}
    (h : classLayers ord m p r = some c) : Nonempty (ScratchWords c.extras 13) := by
  unfold classLayers at h
  split at h
  · cases h
    exact ⟨ScratchWords.empty⟩
  split at h
  · unfold fieldClass at h
    split at h
    · cases h
      exact ⟨ScratchWords.maskPair _ _⟩
    · contradiction
  · contradiction

set_option maxHeartbeats 800000 in
theorem nodeScratchWords {c : ConnectedNode t} (h : buildNode m L t = some c) :
    Nonempty (ScratchWords c.extras 23) := by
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
      have hs (i : Degree P t.cap) := classScratchWords (Option.some_get (ok i)).symm
      exact ⟨ScratchWords.family _ (fun i => Classical.choice (hs i))⟩
    · contradiction
  · contradiction

theorem treeScratchWords (n : ℕ) {c : CompiledTree t} (h : buildTree m L n t = some c) :
    Nonempty (ScratchWords c.postBank.order (40+10*n)) := by
  induction n generalizing t with
  | zero =>
    rw [buildTree] at h
    cases h
    exact ⟨ScratchWords.empty⟩
  | succ n ih =>
    rw [buildTree] at h
    obtain ⟨s,hs,hc⟩ := Option.bind_eq_some_iff.mp h
    unfold collectChildren at hc
    split at hc
    case isFalse => contradiction
    rename_i ok
    cases hc
    obtain ⟨a⟩ := nodeScratchWords hs
    have hy (j : s.labels.carrier) : Nonempty (ScratchWords
        ((if s.stop j then some (CompiledTree.leaf (s.children j))
        else buildTree m L n (s.children j)).get (ok j)).postBank.order (40+10*n)) := by
      have he := Option.some_get (ok j)
      generalize (if s.stop j then some (CompiledTree.leaf (s.children j))
        else buildTree m L n (s.children j)).get (ok j) = v at he ⊢
      dsimp only at he
      split at he
      · cases he
        exact ⟨ScratchWords.empty⟩
      · exact ih he.symm
    let b := ScratchWords.family (labels s.visit) (fun j => Classical.choice (hy j))
    exact ⟨(b.append ((ScratchWords.mask t.order).append a)).widen (by omega)⟩

end QLDPCEncoding.AdditiveFFT
