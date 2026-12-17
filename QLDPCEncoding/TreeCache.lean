import QLDPCEncoding.VisitIndex

namespace QLDPCEncoding.AdditiveFFT
namespace VisitIndex
variable {K : Type} [DecidableEq K] {o : VisitOrder K} {V : K → Type 1}

def entries (o : VisitOrder K) (f : ∀ i, V i) : Array (Σ i, V i) :=
  (o.items.map fun i => (⟨i,f i⟩ : Σ i, V i)).toArray

theorem valid (u : VisitIndex o) (f : ∀ i, V i) (i : K) :
    u.rank i < (entries o f).size := by
  simp [entries,u.eq_position,List.idxOf_lt_length_iff,o.all]

theorem entry_at (u : VisitIndex o) (f : ∀ i, V i) (i : K) :
    (entries o f)[u.rank i]'(u.valid f i) = ⟨i,f i⟩ := by
  simp only [entries,List.getElem_toArray,List.getElem_map]
  exact congrArg (fun j => (⟨j,f j⟩ : Σ i, V i)) (by
    simp [u.eq_position,List.getElem_idxOf])

private def fetch (xs : Array (Σ i, V i)) (n : ℕ) (i : K) (h : n < xs.size)
    (he : xs[n].1 = i) : V i := he ▸ xs[n].2

/-- Materialize the dependent values once. The tag equality is erased. -/
def cache (u : VisitIndex o) (f : ∀ i, V i) : ∀ i, V i :=
  let xs := entries o f
  fun i => fetch xs (u.rank i) i (u.valid f i) (congrArg Sigma.fst (u.entry_at f i))

theorem cache_eq (u : VisitIndex o) (f : ∀ i, V i) : u.cache f = f := by
  funext i
  have aux (x : Σ j, V j) (h : x = ⟨i,f i⟩) : ∀ he : x.1 = i, (he ▸ x.2 : V i) = f i := by
    subst x
    intro he
    rfl
  exact aux _ (u.entry_at f i) (congrArg Sigma.fst (u.entry_at f i))

def complete (o : VisitOrder K) (f : ∀ i, Option (V i)) :=
  o.items.all fun i => (f i).isSome

omit [DecidableEq K] in
theorem complete_iff (o : VisitOrder K) (f : ∀ i, Option (V i)) :
    complete o f = true ↔ ∀ i, (f i).isSome = true := by
  simp [complete,List.all_eq_true,o.all]

end VisitIndex

def cachedChildren {t : Task} (s : ConnectedNode t)
    (cs : ∀ j, Option (CompiledTree (s.children j))) : Option (CompiledTree t) :=
  let xs := (VisitIndex.localIndex s.visit).cache cs
  if h : VisitIndex.complete s.visit xs then
    some (.split s fun j => (xs j).get ((VisitIndex.complete_iff _ _).mp h j))
  else none

theorem cachedChildren_eq {t : Task} (s : ConnectedNode t)
    (cs : ∀ j, Option (CompiledTree (s.children j))) :
    cachedChildren s cs = collectChildren s cs := by
  simp only [cachedChildren,VisitIndex.cache_eq,VisitIndex.complete_iff,collectChildren]

def cachedTree (m L : ℕ) : ℕ → (t : Task) → Option (CompiledTree t)
  | 0, t => some (.leaf t)
  | n+1, t => (buildNode m L t).bind fun s =>
    cachedChildren s fun j =>
      if s.stop j then some (.leaf (s.children j)) else cachedTree m L n (s.children j)

theorem cachedTree_eq (m L n : ℕ) (t : Task) : cachedTree m L n t = buildTree m L n t := by
  induction n generalizing t with
  | zero => rfl
  | succ n ih => simp only [cachedTree,buildTree,cachedChildren_eq,ih]

end QLDPCEncoding.AdditiveFFT
