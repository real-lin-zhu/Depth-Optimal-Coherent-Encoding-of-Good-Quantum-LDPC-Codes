import QLDPCEncoding.CacheCount

namespace QLDPCEncoding.AdditiveFFT
open EvalTree Finset

/-- Total length of the child lists whose lengths are taken by the prefix
directories, including the outer join that consumes this tree. -/
def CompiledTree.prefixVisits : {t : Task} → (c : CompiledTree t) → ℕ
  | _, .leaf _ => 1
  | _, .split s cs =>
    (CompiledTree.split s cs).frontier.order.items.length +
      (s.visit.items.map fun i => prefixVisits (cs i)).sum

variable {t : Task} {m L n : ℕ} {D : ℝ}

theorem CompiledTree.Matches.prefix_bound {c : CompiledTree t} {e : EvalTree m L D t n}
    (h : c.Matches e) :
    c.frontier.order.items.length ≤ c.cacheRows ∧
    c.prefixVisits ≤ (n+1)*c.cacheRows := by
  induction h with
  | leaf => exact ⟨le_rfl,le_rfl⟩
  | @split t n s cs a b v u ys _ ih =>
    let w := CompiledTree.split (s.program a b v u) ys
    have he : w.frontier.order.items.length =
        ∑ i, (ys i).frontier.order.items.length := by
      rw [visitLength]
      change Fintype.card (Σ i, (ys i).frontier.labels.carrier) = _
      rw [Fintype.card_sigma]
      simp only [visitLength]
    have hr : w.cacheRows = 1 + ∑ i, (ys i).cacheRows := by
      change 1 + (s.visit.items.map fun i => (ys i).cacheRows).sum = _
      rw [← rowSum s.visit.unique,visitAll]
    have hp : w.prefixVisits = w.frontier.order.items.length +
        ∑ i, (ys i).prefixVisits := by
      change _ + (s.visit.items.map fun i => (ys i).prefixVisits).sum = _
      rw [← rowSum s.visit.unique,visitAll]
    have ha := sum_le_sum (s := univ) fun i _ => (ih i).1
    have hb : ∑ i, (ys i).prefixVisits ≤ (n+1)*∑ i, (ys i).cacheRows := by
      rw [mul_sum]
      exact sum_le_sum fun i _ => (ih i).2.trans
        (Nat.mul_le_mul_right _ (by split <;> omega))
    change w.frontier.order.items.length ≤ w.cacheRows ∧ w.prefixVisits ≤ (n+1+1)*w.cacheRows
    rw [hp,he,hr,Nat.succ_mul (n+1),mul_add,mul_one]
    omega

variable {K : Type} [DecidableEq K] {B : ℕ}

def stagePrefixVisits (m L B : ℕ) (t : K → Task) (o : VisitOrder K) (u : VisitIndex o) :=
  let cs := u.cache fun i => cachedTree m L B (t i)
  (o.items.map fun i => ((cs i).map CompiledTree.prefixVisits).getD 0).sum

theorem stagePrefixVisits_le {t : K → Task} (o : VisitOrder K) (u : VisitIndex o)
    (a : ∀ i, EvalTree m L D (t i) B) :
    stagePrefixVisits m L B t o u ≤ (B+1)*stageRows m L B t o u := by
  simp only [stagePrefixVisits,stageRows,VisitIndex.cache_eq,cachedTree_eq]
  rw [← rowSum o.unique,← rowSum o.unique,mul_sum]
  apply sum_le_sum
  intro i _
  obtain ⟨c,h,he⟩ := (a i).buildTree_spec
  rw [h]
  exact he.prefix_bound.2

theorem stagePrefixVisits_bound [Fintype K] {q : ℕ} {t : K → Task} (o : VisitOrder K)
    (u : VisitIndex o) (a : ∀ i, EvalTree m L D (t i) B) (s : Settings m L B q D) :
    stagePrefixVisits m L B t o u ≤ (B+1)*(B*volume t + volume (nextFamily a).task) := by
  apply (stagePrefixVisits_le o u a).trans
  rw [stageRows_eq o u a]
  exact Nat.mul_le_mul_left _ (countStage_le s o a)

end QLDPCEncoding.AdditiveFFT
