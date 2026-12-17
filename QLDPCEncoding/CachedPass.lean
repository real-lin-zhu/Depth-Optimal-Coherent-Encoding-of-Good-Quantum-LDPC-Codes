import QLDPCEncoding.TreeCache

namespace QLDPCEncoding.AdditiveFFT

/-- Materialize each child pass before interleaving layers. Otherwise a
lookup at each depth can recursively regenerate the same child circuit. -/
def CompiledTree.cachedReturn (L : ℕ) : {t : Task} → (c : CompiledTree t) → ℕ →
    ReturnPass t.Out c.postBank.index.carrier
  | t, .leaf _, _ => ⟨_,Pass.skip t.Out⟩
  | _, .split s cs, n =>
    let ps := (VisitIndex.localIndex s.visit).cache fun i => cachedReturn L (cs i) (if s.stop i then 0 else n-1)
    let q := parallelReturn s.visit ps ((n-1)*combineDepth L)
    ⟨_,q.2.link (Pass.start s.restore)⟩

def CompiledTree.cachedPrepare (L : ℕ) : {t : Task} → (c : CompiledTree t) → ℕ →
    PreparePass t.In c.preBank.index.carrier
  | t, .leaf _, _ => ⟨_,Pass.skip t.In⟩
  | _, .split s cs, n =>
    let ps := (VisitIndex.localIndex s.visit).cache fun i => cachedPrepare L (cs i) (if s.stop i then 0 else n-1)
    let q := parallelPrepare s.visit ps ((n-1)*(12*(10*L+1)+12))
    ⟨_,(Pass.start s.prepare).link q.2⟩


namespace CompiledTree

theorem cachedReturn_eq (L : ℕ) {t : Task} (c : CompiledTree t) (n : ℕ) :
    c.cachedReturn L n = c.returnPass L n := by
  induction c generalizing n with
  | leaf => rfl
  | split s cs ih =>
    have he := ((VisitIndex.localIndex s.visit).cache_eq
      (fun i => (cs i).cachedReturn L (if s.stop i then 0 else n-1))).trans
        (funext fun i => ih i _)
    rw [cachedReturn,returnPass]
    erw [he]

theorem cachedPrepare_eq (L : ℕ) {t : Task} (c : CompiledTree t) (n : ℕ) :
    c.cachedPrepare L n = c.preparePass L n := by
  induction c generalizing n with
  | leaf => rfl
  | split s cs ih =>
    have he := ((VisitIndex.localIndex s.visit).cache_eq
      (fun i => (cs i).cachedPrepare L (if s.stop i then 0 else n-1))).trans
        (funext fun i => ih i _)
    rw [cachedPrepare,preparePass]
    erw [he]

end CompiledTree
end QLDPCEncoding.AdditiveFFT
