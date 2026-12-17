import QLDPCEncoding.LevelCode

namespace QLDPCEncoding.AdditiveFFT

theorem CompiledTree.passTypes {t : Task} (c : CompiledTree t) (L n : ℕ) :
    (c.preparePass L n).1 = c.frontier.inputs ∧
    (c.returnPass L n).1 = c.frontier.outputs := by
  induction c generalizing n with
  | leaf => exact ⟨rfl,rfl⟩
  | split s cs ih =>
    let k := fun i => if s.stop i then 0 else n-1
    constructor
    · change (Σ i, ((cs i).preparePass L (k i)).1) = Σ i, (cs i).frontier.inputs
      rw [funext fun i => (ih i (k i)).1]
    · change (Σ i, ((cs i).returnPass L (k i)).1) = Σ i, (cs i).frontier.outputs
      rw [funext fun i => (ih i (k i)).2]

variable {K : Type} [Fintype K] [DecidableEq K] {t : K → Task}
  {m L B k q : ℕ}

def LevelCode.Linked (c : LevelCode t q) :=
  c.prepare.1 = c.next.inputs ∧ c.restore.1 = c.next.outputs

theorem compileLevel_linked {o : VisitOrder K} {c : LevelCode t q}
    (h : compileLevel m L B k q t o = some c) : c.Linked := by
  unfold compileLevel at h
  dsimp only at h
  split at h
  case isFalse => contradiction
  rename_i hget
  let W := fun i => (buildTree m L B (t i)).get (hget i)
  unfold finishInterval at h
  obtain ⟨x,hx,rfl⟩ := Option.map_eq_some_iff.mp h
  obtain ⟨y,hy,rfl⟩ := Option.map_eq_some_iff.mp hx
  constructor
  · change (Σ i, ((W i).preparePass L B).1) = Σ i, (W i).frontier.inputs
    rw [funext fun i => ((W i).passTypes L B).1]
  · change (Σ i, ((W i).returnPass L B).1) = Σ i, (W i).frontier.outputs
    rw [funext fun i => ((W i).passTypes L B).2]

end QLDPCEncoding.AdditiveFFT
