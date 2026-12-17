import QLDPCEncoding.NodeSchedule
import QLDPCEncoding.Frontier
import QLDPCEncoding.OrderedFamily

namespace QLDPCEncoding.AdditiveFFT

/-- An interval terminates a branch as soon as the degree class is
small. Every emitted task is eligible at the next interval. -/
def frontierScan (m L : ℕ) : ℕ → ℕ → ℕ → List TaskCode
  | 0, d, k => [⟨d,k,false⟩]
  | n+1, d, k =>
    (nodeSchedule m L d k).flatMap fun x =>
      if x.stop then [⟨x.dim,x.cap,false⟩] else frontierScan m L n x.dim x.cap

namespace EvalTree
noncomputable section
variable {m L n : ℕ} {D : ℝ} {t : Task}

def frontierOrder {t : Task} {n : ℕ} (a : EvalTree m L D t n) :
    VisitOrder a.frontier.labels.carrier :=
  match a with
  | .leaf _ => ⟨[()],List.nodup_singleton _,fun _ => List.mem_singleton_self _⟩
  | .split s cs => s.visit.join (V := fun i => (cs i).frontier.labels.carrier)
      fun i => (cs i).frontierOrder

theorem frontierScan_spec (a : EvalTree m L D t n) :
    a.frontierOrder.items.map (fun i => taskCode (a.frontier.task i) false) =
      frontierScan m L n t.dim t.cap := by
  induction a with
  | leaf t => rfl
  | @split t n s cs ih =>
    let next : ∀ j, VisitOrder (cs j).frontier.labels.carrier := fun j => (cs j).frontierOrder
    let f := fun i : Σ j, (cs j).frontier.labels.carrier =>
      taskCode ((cs i.1).frontier.task i.2) false
    change (s.visit.join next).items.map f = _
    rw [VisitOrder.join_map,frontierScan,← s.schedule,List.flatMap_map]
    apply List.flatMap_congr
    intro i _
    change (cs i).frontierOrder.items.map (fun j => taskCode ((cs i).frontier.task j) false) =
      if s.stop i then [⟨(s.children i).dim,(s.children i).cap,false⟩]
      else frontierScan m L n (s.children i).dim (s.children i).cap
    rw [ih]
    by_cases h : s.stop i <;> simp only [h,if_true,if_false,Bool.false_eq_true,frontierScan]

end
end EvalTree
end QLDPCEncoding.AdditiveFFT
