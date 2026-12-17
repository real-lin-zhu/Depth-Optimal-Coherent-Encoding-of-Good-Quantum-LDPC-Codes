import QLDPCEncoding.ConnectedNode
import QLDPCEncoding.EvalTree

namespace QLDPCEncoding.AdditiveFFT

inductive CompiledTree : Task → Type 1 where
  | leaf (t : Task) : CompiledTree t
  | split {t : Task} (s : ConnectedNode t)
      (children : ∀ j, CompiledTree (s.children j)) : CompiledTree t

def collectChildren {t : Task} (s : ConnectedNode t)
    (cs : ∀ j, Option (CompiledTree (s.children j))) : Option (CompiledTree t) :=
  if h : ∀ j, (cs j).isSome = true then
    some (.split s fun j => (cs j).get (h j))
  else none

private theorem collectSome {t : Task} (s : ConnectedNode t)
    (ys : ∀ j, CompiledTree (s.children j)) :
    collectChildren s (fun j => some (ys j)) = some (.split s ys) := by
  rw [collectChildren,dif_pos (by simp)]
  rfl

def buildTree (m L : ℕ) : ℕ → (t : Task) → Option (CompiledTree t)
  | 0, t => some (.leaf t)
  | n+1, t => (buildNode m L t).bind fun s =>
    collectChildren s fun j =>
      if s.stop j then some (.leaf (s.children j)) else buildTree m L n (s.children j)

variable {m L n : ℕ} {D : ℝ} {t : Task}

inductive CompiledTree.Matches :
    {t : Task} → {n : ℕ} → CompiledTree t → EvalTree m L D t n → Prop where
  | leaf (t : Task) : Matches (.leaf t) (.leaf t)
  | split {t : Task} {n : ℕ} {s : Transition t m L D}
      {cs : ∀ j, EvalTree m L D (s.children j) (if s.stop j then 0 else n)}
      (a : WireOrder (PrepWork s.groups))
      (b : WireOrder (Σ i, (s.groups i).scratch.carrier))
      (v : PrepWork s.groups ≃ s.preWork.carrier)
      (u : (Σ i, (s.groups i).scratch.carrier) ≃ s.postWork.carrier)
      {ys : ∀ j, CompiledTree (s.children j)}
      (h : ∀ j, Matches (ys j) (cs j)) :
      Matches (.split (s.program a b v u) ys) (.split s cs)

theorem EvalTree.buildTree_spec (e : EvalTree m L D t n) :
    ∃ y, buildTree m L n t = some y ∧ y.Matches e := by
  induction e with
  | leaf t => exact ⟨_,rfl,.leaf t⟩
  | @split t n s cs ih =>
    obtain ⟨a,b,v,u,hs⟩ := s.buildNode_spec
    choose ys he hm using ih
    refine ⟨_,?_,.split a b v u hm⟩
    rw [buildTree,hs,Option.bind_some]
    have hc : (fun j => if s.stop j then some (CompiledTree.leaf (s.children j))
        else buildTree m L n (s.children j)) = fun j => some (ys j) := by
      funext j
      rw [← he j]
      split <;> rfl
    change collectChildren (s.program a b v u) (fun j => if s.stop j then
      some (.leaf (s.children j)) else buildTree m L n (s.children j)) = _
    refine (congrArg (collectChildren (s.program a b v u)) hc).trans ?_
    exact collectSome (s.program a b v u) ys

end QLDPCEncoding.AdditiveFFT
