import QLDPCEncoding.RestoreDirectory
import QLDPCEncoding.TreeSpace

namespace QLDPCEncoding.AdditiveFFT
open WireOrder

variable {t : Task} {m L n : ℕ} {D : ℝ}

theorem generatedRestoreVisits (e : EvalTree m L D t n) {c : CompiledTree t}
    (hc : buildTree m L n t = some c) :
    c.postBank.order.visits ≤ 1+150*n*c.postBank.order.size := by
  induction e with
  | leaf =>
    rw [buildTree] at hc
    cases hc
    exact le_rfl
  | @split t n s cs ih =>
    obtain ⟨a,b,v,u,hs⟩ := s.buildNode_spec
    choose ys he _ using fun i => (cs i).buildTree_spec
    have eq : (fun j => if s.stop j then some (CompiledTree.leaf (s.children j))
        else buildTree m L n (s.children j)) = fun j => some (ys j) := by
      funext j
      rw [← he j]
      split <;> rfl
    rw [buildTree,hs,Option.bind_some] at hc
    change collectChildren (s.program a b v u) (fun j => if s.stop j then
      some (.leaf (s.children j)) else buildTree m L n (s.children j)) = _ at hc
    have hx := (congrArg (collectChildren (s.program a b v u)) eq).symm.trans hc
    have hr (z : ConnectedNode t) (f : ∀ i, CompiledTree (z.children i)) :
        collectChildren z (fun j => some (f j)) = some (.split z f) := by
      rw [collectChildren,dif_pos (by simp)]
      rfl
    replace hx := (hr (s.program a b v u) ys).symm.trans hx
    cases hx

    let y := (Bank.family s.visit (fun j => (ys j).postBank)).order
    have hb : ∀ j, (ys j).postBank.order.visits ≤ 1+150*n*(ys j).postBank.order.size := by
      intro j
      exact (ih j (he j)).trans (Nat.add_le_add_left (Nat.mul_le_mul_right _
        (Nat.mul_le_mul_left _ (by split <;> omega))) _)
    have hy := bankJoinCost s.visit (fun j => (ys j).postBank) hb
    change y.visits ≤ 1+s.visit.items.length+(1*s.visit.items.length+150*n*y.size)+
      12*(1+s.visit.items.length+y.size) at hy
    have hn := nodeRestoreCost hs
    change b.visits ≤ 13+28*2^t.dim+19*b.size at hn
    have hl : s.visit.items.length ≤ 2^t.dim*2 := by
      rw [show s.visit.items.length = Fintype.card s.labels.carrier from (labels s.visit).length,← pow_succ]
      exact labelSpace s
    have hp : 1 ≤ 2^t.dim := Nat.one_le_two_pow
    change (y.append ((masks t.order).append b)).visits ≤
      1+150*(n+1)*(y.append ((masks t.order).append b)).size
    obtain ⟨hv,hl'⟩ := masks_cost t.order
    change (masks t.order).size = 2^t.dim at hl'
    simp only [append_visits,append_size,hv,hl',mul_add,add_mul,mul_one]
    omega

end QLDPCEncoding.AdditiveFFT
