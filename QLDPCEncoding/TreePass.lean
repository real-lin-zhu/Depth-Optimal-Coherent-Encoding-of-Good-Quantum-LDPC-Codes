import QLDPCEncoding.ForwardPass
import QLDPCEncoding.CompiledStorage

namespace QLDPCEncoding.AdditiveFFT

abbrev ReturnPass (J W : Type) := Σ I : Type, Pass I J W
abbrev PreparePass (I W : Type) := Σ J : Type, Pass I J W

variable {R : Type} {X U : R → Type}

def parallelReturn (o : VisitOrder R) (ps : ∀ i, ReturnPass (X i) (U i)) (n : ℕ) :
    ReturnPass (Σ i, X i) (Σ i, U i) :=
  ⟨Σ i, (ps i).1,Pass.parallel o (fun i => (ps i).2) n⟩

def parallelPrepare (o : VisitOrder R) (ps : ∀ i, PreparePass (X i) (U i)) (n : ℕ) :
    PreparePass (Σ i, X i) (Σ i, U i) :=
  ⟨Σ i, (ps i).1,Pass.parallel o (fun i => (ps i).2) n⟩

def CompiledTree.returnPass (L : ℕ) : {t : Task} → (c : CompiledTree t) → ℕ →
    ReturnPass t.Out c.postBank.index.carrier
  | t, .leaf _, _ => ⟨_,Pass.skip t.Out⟩
  | _, .split s cs, n =>
    let ps := fun i => returnPass L (cs i) (if s.stop i then 0 else n-1)
    let q := parallelReturn s.visit ps ((n-1)*combineDepth L)
    ⟨_,q.2.link (Pass.start s.restore)⟩

def CompiledTree.preparePass (L : ℕ) : {t : Task} → (c : CompiledTree t) → ℕ →
    PreparePass t.In c.preBank.index.carrier
  | t, .leaf _, _ => ⟨_,Pass.skip t.In⟩
  | _, .split s cs, n =>
    let ps := fun i => preparePass L (cs i) (if s.stop i then 0 else n-1)
    let q := parallelPrepare s.visit ps ((n-1)*(12*(10*L+1)+12))
    ⟨_,(Pass.start s.prepare).link q.2⟩

end QLDPCEncoding.AdditiveFFT
