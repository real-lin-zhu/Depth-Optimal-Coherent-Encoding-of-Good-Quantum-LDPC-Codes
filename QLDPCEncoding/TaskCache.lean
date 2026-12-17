import QLDPCEncoding.NodeTapes
import QLDPCEncoding.CacheCount

namespace QLDPCEncoding.AdditiveFFT.TaskTape
open EvalTree Finset
variable {m L n B q k : ℕ} {D : ℝ} {t : Task}

def localRun (m L : ℕ) (t : Task) := run (Equiv.refl (Fin (10*L))) m t.dim t.cap

/-- The printed records are consumed in exactly the order of the child
cache. Each stopped task is present in its parent but has no children. -/
def agrees (m L : ℕ) : {t : Task} → CompiledTree t → Prop
  | _,.leaf _ => True
  | t,.split s cs =>
    (localRun m L t).value.map decode =
      s.visit.items.map (fun i => taskCode (s.children i) (s.stop i)) ∧
    ∀ i, agrees m L (cs i)

def treeWork (m L : ℕ) : {t : Task} → CompiledTree t → ℕ
  | _,.leaf _ => 0
  | t,.split s cs =>
    (localRun m L t).work + (s.visit.items.map fun i => treeWork m L (cs i)).sum

theorem tree_spec (s : Settings m L B q D) (hl : L = Nat.clog 2 (m+2))
    {c : CompiledTree t} {e : EvalTree m L D t n} (h : c.Matches e)
    (hd : t.dim ≤ m) (hk : t.cap ≤ m) :
    agrees m L c ∧ treeWork m L c ≤ c.cacheRows*m^40 := by
  induction h with
  | leaf => exact ⟨trivial,Nat.zero_le _⟩
  | @split t n a cs x y v w ys _ ih =>
    have ht (i : a.labels.carrier) := ih i
      ((Nat.le_add_right _ _).trans ((a.shape i).2.1.trans hd)) ((a.shape i).1.trans hk)
    refine ⟨⟨(run_eq _ _ _ _).trans a.schedule.symm,fun i => (ht i).1⟩,?_⟩
    change (localRun m L t).work + (a.visit.items.map fun i => treeWork m L (ys i)).sum ≤
      (1+(a.visit.items.map fun i => (ys i).cacheRows).sum)*m^40
    rw [add_mul,one_mul,← rowSum a.visit.unique,← rowSum a.visit.unique,visitAll,sum_mul]
    have hL := s.hl
    have hLm := s.hL
    exact Nat.add_le_add (run_work _ (by omega) hl (by omega) hLm hd hk)
      (sum_le_sum fun i _ => (ht i).2)

variable {K : Type} [Fintype K] [DecidableEq K] {r : ℕ}

def stageWork (m L B : ℕ) (t : K → Task) (o : VisitOrder K) (u : VisitIndex o) :=
  let cs := u.cache fun i => cachedTree m L B (t i)
  (o.items.map fun i => ((cs i).map (treeWork m L)).getD 0).sum

def stageOK (m L B : ℕ) (t : K → Task) (o : VisitOrder K) (u : VisitIndex o) :=
  ∀ i, ∃ c, (u.cache fun j => cachedTree m L B (t j)) i = some c ∧ agrees m L c

theorem stage_spec (s : Settings m L B q D) (hl : L = Nat.clog 2 (m+2))
    (t : K → Task) (o : VisitOrder K) (u : VisitIndex o)
    (a : ∀ i, EvalTree m L D (t i) B) (h : ∀ i, Ready m L B q r D (t i)) :
    stageOK m L B t o u ∧ stageWork m L B t o u ≤ stageRows m L B t o u*m^40 := by
  have hc (i : K) : (t i).cap ≤ m := by
    have hm : (((t i).dim - r*B*(10*L+1) : ℕ) : ℝ) ≤ m := by
      exact_mod_cast (Nat.sub_le _ _).trans (h i).1
    have hn : ((t i).cap : ℝ) ≤ m := by linarith [(h i).2.2.1,s.hd]
    exact_mod_cast hn
  simp only [stageOK,stageWork,stageRows,VisitIndex.cache_eq,cachedTree_eq]
  constructor
  · intro i
    obtain ⟨c,he,hh⟩ := (a i).buildTree_spec
    exact ⟨c,he,(tree_spec s hl hh (h i).1 (hc i)).1⟩
  · rw [← rowSum o.unique,← rowSum o.unique,visitAll,sum_mul]
    apply sum_le_sum
    intro i _
    obtain ⟨c,he,hh⟩ := (a i).buildTree_spec
    rw [he]
    exact (tree_spec s hl hh (h i).1 (hc i)).2

def planWork (m L B k q : ℕ) : ℕ → {K : Type} → [Fintype K] → [DecidableEq K] →
    (t : K → Task) → (o : VisitOrder K) → VisitIndex o → ℕ
  | 0, _, _, _, _, _, _ => 0
  | r+1, _, _, _, t, o, u =>
    stageWork m L B t o u +
      match indexedLevel m L B k q t o u u.labels with
      | none => 0
      | some z => planWork m L B k q r z.1.next.task z.1.next.order z.2

def planOK (m L B k q : ℕ) : ℕ → {K : Type} → [Fintype K] → [DecidableEq K] →
    (t : K → Task) → (o : VisitOrder K) → VisitIndex o → Prop
  | 0, _, _, _, _, _, _ => True
  | r+1, _, _, _, t, o, u =>
    stageOK m L B t o u ∧
      match indexedLevel m L B k q t o u u.labels with
      | none => False
      | some z => planOK m L B k q r z.1.next.task z.1.next.order z.2

theorem plan_spec (s : Settings m L B q D) (hk : D = (m:ℝ)/2-k)
    (hl : L = Nat.clog 2 (m+2))
    (r : ℕ) (t : K → Task) (o : VisitOrder K) (u : VisitIndex o)
    (h : ∀ i, Ready m L B q r D (t i)) :
    planOK m L B k q r t o u ∧
    planWork m L B k q r t o u ≤ cachePlan m L B k q r t o u*m^40 := by
  induction r generalizing K with
  | zero => exact ⟨trivial,Nat.zero_le _⟩
  | succ r ih =>
    obtain ⟨a,W,P,A,ha,_⟩ := compileLevel_spec o s hk h
    change compileLevel m L B k q t o = some (checkedLevel a o W P A) at ha
    obtain ⟨ok,hw⟩ := stage_spec s hl t o u a h
    have he := (indexedLevel_eq m L B k q t o u).trans ha
    obtain ⟨⟨c,v⟩,hc,hv⟩ := Option.map_eq_some_iff.mp he
    change c = checkedLevel a o W P A at hv
    subst c
    obtain ⟨ho,hp⟩ := ih _ (nextOrder a o) v (familyReady a h)
    rw [planOK,planWork,cachePlan,hc,add_mul]
    exact ⟨⟨ok,ho⟩,Nat.add_le_add hw hp⟩

end QLDPCEncoding.AdditiveFFT.TaskTape
