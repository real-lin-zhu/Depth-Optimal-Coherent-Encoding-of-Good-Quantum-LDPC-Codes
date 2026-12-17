import QLDPCEncoding.NodeDirectory
import QLDPCEncoding.CompiledStorage

namespace QLDPCEncoding.AdditiveFFT
open WireOrder

variable {K : Type} [Fintype K] [DecidableEq K] {m L n : ℕ} {t : Task}

theorem bankJoinCost (o : VisitOrder K) (f : K → Bank) {a b : ℕ}
    (h : ∀ i, (f i).order.visits ≤ a+b*(f i).order.size) :
    let w := (Bank.family o f).order
    w.visits ≤ 1+o.items.length + (a*o.items.length+b*w.size) +
      12*(1+o.items.length+w.size) := by
  have hv := family_bound (labels o) (fun i => (f i).order) h
  have he : (labels o).visits = 1+o.items.length := by
    simp [labels,visits,KeyBlock.raw]
  rw [he] at hv
  exact hv

theorem inputDirectory (o : VisitOrder K) (f : K → Task) :
    let w := (Bank.family o (fun i => (f i).inputs)).order
    o.items.length ≤ w.size ∧ w.visits ≤ 13+27*w.size := by
  have hv := bankJoinCost o (fun i => (f i).inputs) (a := 1) (b := 1) (fun i => by
    rw [one_mul]; exact (active_cost (f i).order (f i).cap).le)
  have hn : o.items.length ≤ (Bank.family o (fun i => (f i).inputs)).order.size :=
    family_nonempty (labels o) (fun i => (f i).inputs.order)
      (fun i => List.length_pos_of_mem ((f i).inputs.order.all ⟨∅,by simp⟩))
  dsimp only at hv ⊢
  exact ⟨hn,by omega⟩

def treeRate (L n : ℕ) := (300+260*L)*(n+1)

theorem directoryStep (s : ConnectedNode t) (hs : buildNode m L t = some s)
    (cs : ∀ j, CompiledTree (s.children j))
    (ih : ∀ j, (cs j).preBank.order.visits ≤
      treeRate L n + treeRate L n * (cs j).preBank.order.size) :
    let w := (CompiledTree.split s cs).preBank.order
    w.visits ≤ treeRate L (n+1) + treeRate L (n+1)*w.size := by
  let x := (Bank.family s.visit (fun j => (s.children j).inputs)).order
  let y := (Bank.family s.visit (fun j => (cs j).preBank)).order
  obtain ⟨hn,hx⟩ := inputDirectory s.visit s.children
  have hv := bankJoinCost s.visit (fun j => (cs j).preBank) ih
  have ha := nodeDirectory hs
  change s.visit.items.length ≤ x.size at hn
  change x.visits ≤ 13+27*x.size at hx
  change y.visits ≤ 1+s.visit.items.length + (treeRate L n*s.visit.items.length +
    treeRate L n*y.size)+12*(1+s.visit.items.length+y.size) at hv
  change ((x.append s.temps).append y).visits ≤ treeRate L (n+1) +
    treeRate L (n+1)*((x.append s.temps).append y).size
  have hr : treeRate L (n+1) = treeRate L n + (300+260*L) := by
    unfold treeRate
    rw [Nat.mul_succ]
  have hb := Nat.mul_le_mul_left (treeRate L n) hn
  simp only [append_visits,append_size,hr,add_mul,mul_add]
  omega

theorem treeDirectory (n : ℕ) {c : CompiledTree t} (h : buildTree m L n t = some c) :
    c.preBank.order.visits ≤ treeRate L n + treeRate L n*c.preBank.order.size := by
  induction n generalizing t with
  | zero =>
    rw [buildTree] at h
    cases h
    exact Nat.le_add_right _ _ |>.trans' (by change 1 ≤ treeRate L 0; simp [treeRate]; omega)
  | succ n ih =>
    rw [buildTree] at h
    obtain ⟨s,hs,hc⟩ := Option.bind_eq_some_iff.mp h
    unfold collectChildren at hc
    split at hc
    case isFalse => contradiction
    rename_i ok
    cases hc
    apply directoryStep s hs
    intro j
    have he := Option.some_get (ok j)
    generalize (if s.stop j then some (CompiledTree.leaf (s.children j))
      else buildTree m L n (s.children j)).get (ok j) = v at he ⊢
    dsimp only at he
    split at he
    · cases he
      apply Nat.le_trans _ (Nat.le_add_right _ _)
      change 1 ≤ treeRate L n
      unfold treeRate
      exact Nat.one_le_iff_ne_zero.mpr (by positivity)
    · exact ih he.symm

end QLDPCEncoding.AdditiveFFT
