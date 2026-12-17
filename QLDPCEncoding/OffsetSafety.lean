import QLDPCEncoding.IndexBudget

namespace QLDPCEncoding.AdditiveFFT
open EvalTree VisitIndex TailEvaluation Finset

def validOffsets {K : Type} {V : K → Type} (w : ℕ) (o : VisitOrder K)
    (p : ∀ i, VisitOrder (V i)) (b : ∀ i, VisitIndex (p i)) : Prop :=
  (offsets p w o.items (digits w 0)).value =
    (directory b o.items 0).map (fun x => digits w x.2.1) ∧
  (∀ x ∈ directory b o.items 0, x.2.1 < 2^w) ∧
  (o.items.map fun i => (p i).items.length).sum < 2^w

def CompiledTree.safe (w : ℕ) : {t : Task} → CompiledTree t → Prop
  | _, .leaf _ => True
  | _, .split s cs =>
    validOffsets w s.visit (fun i => (cs i).frontier.order) (fun i => (cs i).visits) ∧
    ∀ i, (cs i).safe w

variable {K : Type} [Fintype K] [DecidableEq K] {t : K → Task} {w : ℕ}

def familySafe (w : ℕ) (o : VisitOrder K) (cs : ∀ i, CompiledTree (t i)) : Prop :=
  validOffsets w o (fun i => (cs i).frontier.order) (fun i => (cs i).visits) ∧
  ∀ i, (cs i).safe w

theorem familySafe_of_rows (hw : 1 ≤ w) (o : VisitOrder K) (cs : ∀ i, CompiledTree (t i))
    (hs : (o.items.map fun i => (cs i).cacheRows).sum < 2^w)
    (ih : ∀ i, (cs i).frontier.order.items.length ≤ (cs i).cacheRows ∧
      ((cs i).cacheRows < 2^w → (cs i).safe w)) :
    familySafe w o cs := by
  rw [← rowSum o.unique,visitAll] at hs
  have hf : (o.items.map fun i => (cs i).frontier.order.items.length).sum < 2^w := by
    rw [← rowSum o.unique,visitAll]
    exact lt_of_le_of_lt (sum_le_sum fun i _ => (ih i).1) hs
  refine ⟨⟨(offsets_spec _ _ _ _ hw).1,directory_fits _ _ _ _ (by simpa using hf),hf⟩,?_⟩
  intro i
  exact (ih i).2 (lt_of_le_of_lt (single_le_sum (f := fun j => (cs j).cacheRows)
    (fun _ _ => Nat.zero_le _) (mem_univ i)) hs)

theorem CompiledTree.safe_of_rows (hw : 1 ≤ w) {x : Task} (c : CompiledTree x) :
    c.frontier.order.items.length ≤ c.cacheRows ∧ (c.cacheRows < 2^w → c.safe w) := by
  induction c with
  | leaf => exact ⟨le_rfl,fun _ => trivial⟩
  | split s cs ih =>
    rw [cacheRows]
    constructor
    · rw [visitLength,← rowSum s.visit.unique,visitAll]
      change Fintype.card (Σ i, (cs i).frontier.labels.carrier) ≤ _
      rw [Fintype.card_sigma]
      apply le_trans _ (Nat.le_add_left _ _)
      apply sum_le_sum
      intro i _
      rw [← visitLength (cs i).frontier.order]
      exact (ih i).1
    · intro h
      exact familySafe_of_rows hw s.visit cs (by omega) ih

def stageSafe (m L B w : ℕ) (t : K → Task) (o : VisitOrder K) (u : VisitIndex o) : Prop :=
  let cs := u.cache fun i => cachedTree m L B (t i)
  ∀ h : VisitIndex.complete o cs = true,
    familySafe w o (fun i => (cs i).get ((VisitIndex.complete_iff _ _).mp h i))

theorem stageSafe_of_rows (hw : 1 ≤ w) (m L B : ℕ) (t : K → Task) (o : VisitOrder K)
    (u : VisitIndex o) (hs : stageRows m L B t o u < 2^w) : stageSafe m L B w t o u := by
  let cs := u.cache fun i => cachedTree m L B (t i)
  intro h
  let a := fun i => (cs i).get ((VisitIndex.complete_iff _ _).mp h i)
  have he (i : K) : cs i = some (a i) := (Option.some_get _).symm
  apply familySafe_of_rows hw o a _ (fun i => (a i).safe_of_rows hw)
  change (o.items.map fun i => ((cs i).map CompiledTree.cacheRows).getD 0).sum < 2^w at hs
  simpa only [he,Option.map_some,Option.getD_some] using hs

def offsetsSafe (m L B k q : ℕ) : ℕ → {K : Type} → [Fintype K] → [DecidableEq K] →
    (t : K → Task) → (o : VisitOrder K) → VisitIndex o → Prop
  | 0, _, _, _, _, _, _ => True
  | r+1, _, _, _, t, o, u =>
    stageSafe m L B (indexWidth m) t o u ∧
      match indexedLevel m L B k q t o u u.labels with
      | none => True
      | some z => offsetsSafe m L B k q r z.1.next.task z.1.next.order z.2

theorem offsetsSafe_of_rows (m L B k q r : ℕ) (t : K → Task) (o : VisitOrder K)
    (u : VisitIndex o) (hs : cachePlan m L B k q r t o u < 2^indexWidth m) :
    offsetsSafe m L B k q r t o u := by
  induction r generalizing K with
  | zero => trivial
  | succ r ih =>
    rw [cachePlan] at hs
    rw [offsetsSafe]
    refine ⟨stageSafe_of_rows (by unfold indexWidth; omega) m L B t o u (by omega),?_⟩
    split
    · trivial
    rename_i z hz
    rw [hz] at hs
    exact ih _ _ _ (lt_of_le_of_lt (Nat.le_add_left _ _) hs)

theorem verifiedOffsets {m L B k q : ℕ} {D : ℝ} (s : Settings m L B q D)
    (hk : D = (m:ℝ)/2-k) (hb : B ≤ m) (r : ℕ) (t : K → Task)
    (o : VisitOrder K) (u : VisitIndex o) (h : ∀ i, Ready m L B q r D (t i))
    (hv : volume t ≤ 2^m) :
    offsetsSafe m L B k q r t o u ∧
    indexWork m L B k q r t o u ≤ volume t * (5*(m+1)+4)*(2*m+1)*tableRate (indexWidth m) :=
  ⟨offsetsSafe_of_rows m L B k q r t o u (indexWidth_spec s hk hb r t o u h hv),
    indexWork_le s hk hb r t o u h⟩

end QLDPCEncoding.AdditiveFFT
