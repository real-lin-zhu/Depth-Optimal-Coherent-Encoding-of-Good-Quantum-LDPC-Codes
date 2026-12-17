import QLDPCEncoding.PrepareWords
import QLDPCEncoding.DegreeTailEvaluation

namespace QLDPCEncoding.AdditiveFFT
open WireOrder EvalTree

variable {K : Type} [Fintype K] [DecidableEq K] {m L B k q : ℕ}
    {t : K → Task} {o : VisitOrder K}

theorem levelWords {z : LevelCode t q} (h : compileLevel m L B k q t o = some z) :
    Nonempty (ScratchWords z.memory.order (60+14*B)) := by
  unfold compileLevel at h
  dsimp only at h
  split at h
  next ok =>
    obtain ⟨_,_,rfl⟩ := Option.map_eq_some_iff.mp h
    have hs (i : K) := treePrepareWords B (Option.some_get (ok i)).symm
    exact ⟨(ScratchWords.family (labels o) (fun i => Classical.choice (hs i))).widen (by omega)⟩
  · contradiction

theorem forestWords (r : ℕ) {z : ForestImage t q}
    (h : compileForest m L B k q r t o = some z) :
    Nonempty (ScratchWords z.memory.order (60+14*B+4*r)) := by
  induction r generalizing K with
  | zero =>
    rw [compileForest] at h
    cases h
    let a := ScratchWords.family (labels o) (T := fun i => (t i).Out ⊕ Empty)
      (fun i => (ScratchWords.mask (t i).order).append (ScratchWords.empty (c := 0)))
    exact ⟨a.widen (by omega)⟩
  | succ r ih =>
    rw [compileForest] at h
    split at h
    · contradiction
    next c hc =>
      obtain ⟨p,hp,rfl⟩ := Option.map_eq_some_iff.mp h
      obtain ⟨a⟩ := levelWords hc
      obtain ⟨b⟩ := ih hp
      let v := ScratchWords.family (labels o) (T := fun i => (t i).Out)
        (fun i => ScratchWords.mask (t i).order)
      exact ⟨((a.append b).append v).widen (by omega)⟩

namespace EvalTree
variable {P U : Type} [Fintype P] [Fintype U] [DecidableEq P] [DecidableEq U]
    {po : Fin (Fintype.card P) ≃ P} {vo : Fin (Fintype.card U) ≃ U}

theorem sliceWords {z : AdderImage (Active (P ⊕ U) k) (Finset (P ⊕ U))}
    (h : slicedLayers po vo m L B k q = some z) :
    Nonempty (ScratchWords z.1.order (68+14*B+4*L)) := by
  unfold slicedLayers familyLayers at h
  obtain ⟨_,hm,rfl⟩ := Option.map_eq_some_iff.mp h
  obtain ⟨c,hc,rfl⟩ := Option.map_eq_some_iff.mp hm
  obtain ⟨a⟩ := forestWords L hc
  let b := a.append (ScratchWords.index (Equiv.refl (Fin (3*q))))
  let i := ScratchWords.activeMask vo k
  let x := ScratchWords.familyWith (T := fun _ => Active U k) (ScratchWords.mask po) (fun _ => i)
  let y := ScratchWords.familyWith (T := fun _ => Empty) i (fun _ => ScratchWords.empty (c := 0))
  exact ⟨(x.append (y.append b)).widen (by omega)⟩

end EvalTree
end QLDPCEncoding.AdditiveFFT
