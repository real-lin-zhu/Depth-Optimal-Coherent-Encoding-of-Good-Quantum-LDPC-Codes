import QLDPCEncoding.IndexedForest
import QLDPCEncoding.DescriptorCount

namespace QLDPCEncoding.AdditiveFFT
open EvalTree

/-- One row for this task in its parent's cache, plus the rows allocated
by recursive calls. Stopped children still occupy a row. -/
def CompiledTree.cacheRows : {t : Task} → CompiledTree t → ℕ
  | _, .leaf _ => 1
  | _, .split s cs => 1 + (s.visit.items.map fun i => cacheRows (cs i)).sum

variable {m L n B q k : ℕ} {D : ℝ} {t : Task}

theorem CompiledTree.Matches.cacheRows {c : CompiledTree t} {e : EvalTree m L D t n}
    (h : c.Matches e) : c.cacheRows = descriptorCount m L n t.dim t.cap := by
  induction h with
  | leaf => rfl
  | @split t n s cs a b v u ys _ ih =>
    rw [descriptorCount,← s.schedule,List.map_map]
    change 1 + (s.visit.items.map fun i => (ys i).cacheRows).sum = _
    congr 2
    apply List.map_congr_left
    intro i _
    rw [ih]
    change descriptorCount m L (if s.stop i then 0 else n) _ _ =
      if s.stop i then 1 else descriptorCount m L n (s.children i).dim (s.children i).cap
    split <;> rfl

variable {K : Type} [Fintype K] [DecidableEq K]

def stageRows (m L B : ℕ) (t : K → Task) (o : VisitOrder K) (u : VisitIndex o) :=
  let cs := u.cache fun i => cachedTree m L B (t i)
  (o.items.map fun i => ((cs i).map CompiledTree.cacheRows).getD 0).sum

omit [Fintype K] in
theorem stageRows_eq {t : K → Task} (o : VisitOrder K) (u : VisitIndex o)
    (a : ∀ i, EvalTree m L D (t i) B) :
    stageRows m L B t o u = countStage m L B (o.items.map (codeOf t)) := by
  simp only [stageRows,VisitIndex.cache_eq,cachedTree_eq,countStage,List.map_map]
  apply congrArg List.sum
  apply List.map_congr_left
  intro i _
  obtain ⟨c,h,he⟩ := (a i).buildTree_spec
  rw [h]
  exact he.cacheRows

def cachePlan (m L B k q : ℕ) : ℕ → {K : Type} → [Fintype K] → [DecidableEq K] →
    (t : K → Task) → (o : VisitOrder K) → VisitIndex o → ℕ
  | 0, _, _, _, _, _, _ => 0
  | r+1, _, _, _, t, o, u =>
    stageRows m L B t o u +
      match indexedLevel m L B k q t o u u.labels with
      | none => 0
      | some z => cachePlan m L B k q r z.1.next.task z.1.next.order z.2

theorem cachePlan_le (s : Settings m L B q D) (hk : D = (m:ℝ)/2-k)
    (r : ℕ) (t : K → Task) (o : VisitOrder K) (u : VisitIndex o)
    (h : ∀ i, Ready m L B q r D (t i)) :
    cachePlan m L B k q r t o u ≤ countPlan m L B r (o.items.map (codeOf t)) := by
  induction r generalizing K with
  | zero => exact Nat.zero_le _
  | succ r ih =>
    obtain ⟨a,W,P,A,hl,_⟩ := compileLevel_spec o s hk h
    change compileLevel m L B k q t o = some (checkedLevel a o W P A) at hl
    rw [cachePlan,countPlan,stageRows_eq o u a]
    apply Nat.add_le_add_left
    split
    · exact Nat.zero_le _
    rename_i z hz
    have he := (indexedLevel_eq m L B k q t o u).trans hl
    rw [hz,Option.map_some] at he
    rcases z with ⟨c,v⟩
    obtain rfl : c = checkedLevel a o W P A := Option.some.inj he
    have hr := ih _ (nextOrder a o) v (familyReady a h)
    rw [List.flatMap_map]
    exact hr.trans_eq (congrArg (countPlan m L B r) (nextOrder_eq a o))

theorem cacheRows_bound (s : Settings m L B q D) (hk : D = (m:ℝ)/2-k)
    (r : ℕ) (t : K → Task) (o : VisitOrder K) (u : VisitIndex o)
    (h : ∀ i, Ready m L B q r D (t i)) :
    cachePlan m L B k q r t o u ≤ (2*B+1)*volume t :=
  (cachePlan_le s hk r t o u h).trans (countPlan_le s r o t h)

end QLDPCEncoding.AdditiveFFT
