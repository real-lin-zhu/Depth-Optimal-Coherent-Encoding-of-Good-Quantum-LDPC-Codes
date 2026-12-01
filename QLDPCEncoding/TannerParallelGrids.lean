import QLDPCEncoding.TannerGridConflicts

/-!
# Four-class selection of disjoint decoder grids

At each pass, all eligible grids of one vertex class can be taken together.
Every rejected candidate shares a face with a grid taken in an earlier pass.
-/

namespace QLDPCEncoding.Tanner

open scoped BigOperators

noncomputable section

variable {A B G : Type} [Group G] [Fintype A] [Fintype B] [Fintype G]
  [DecidableEq A] [DecidableEq B] [DecidableEq G]
  (L : PairedLabels A G) (R : PairedLabels B G)

private def coveredGrids (selected : Finset (Vertex G)) : Finset (Vertex G) :=
  selected.biUnion (gridNeighbors L R)

private theorem coveredGrids_mono {s t : Finset (Vertex G)} (h : s ⊆ t) : coveredGrids L R s ⊆ coveredGrids L R t := by
  intro v hv
  obtain ⟨u, hu, hvu⟩ := Finset.mem_biUnion.mp hv
  exact Finset.mem_biUnion.mpr ⟨u, h hu, hvu⟩

private theorem grid_disjoint_of_notCovered {s : Finset (Vertex G)} {u v : Vertex G}
    (hu : u ∈ s) (hv : v ∉ coveredGrids L R s) : Disjoint (gridFaces L R u) (gridFaces L R v) := by
  apply Finset.disjoint_left.mpr
  intro p hpu hpv
  apply hv
  refine Finset.mem_biUnion.mpr ⟨u, hu, (mem_gridNeighbors L R u v).mpr (Or.inr ?_)⟩
  exact ⟨p, Finset.mem_inter.mpr ⟨hpu, hpv⟩⟩

private def selectClass (candidates selected : Finset (Vertex G)) (k : Bool × Bool) : Finset (Vertex G) :=
  selected ∪ candidates.filter fun v => (v.1, v.2.1) = k ∧ v ∉ coveredGrids L R selected

private theorem subset_selectClass (candidates selected : Finset (Vertex G)) (k : Bool × Bool) :
    selected ⊆ selectClass L R candidates selected k := fun _ hv => Finset.mem_union_left _ hv

private theorem selectClass_subset {candidates selected : Finset (Vertex G)} (h : selected ⊆ candidates)
    (k : Bool × Bool) : selectClass L R candidates selected k ⊆ candidates := by
  intro v hv
  rcases Finset.mem_union.mp hv with hsel | hnew
  · exact h hsel
  · exact (Finset.mem_filter.mp hnew).1

private theorem selectClass_disjoint (candidates selected : Finset (Vertex G)) (k : Bool × Bool)
    (hs : (selected : Set (Vertex G)).PairwiseDisjoint (gridFaces L R)) :
    (selectClass L R candidates selected k : Set (Vertex G)).PairwiseDisjoint (gridFaces L R) := by
  intro u hu v hv hne
  rcases Finset.mem_union.mp hu with hu | hu <;> rcases Finset.mem_union.mp hv with hv | hv
  · exact hs hu hv hne
  · exact grid_disjoint_of_notCovered L R hu (Finset.mem_filter.mp hv).2.2
  · exact (grid_disjoint_of_notCovered L R hv (Finset.mem_filter.mp hu).2.2).symm
  · exact gridFaces_disjoint_of_sameClass L R
      ((Finset.mem_filter.mp hu).2.1.trans (Finset.mem_filter.mp hv).2.1.symm) hne

private theorem selectClass_covers (candidates selected : Finset (Vertex G)) {v : Vertex G} (hv : v ∈ candidates) :
    v ∈ coveredGrids L R (selectClass L R candidates selected (v.1, v.2.1)) := by
  by_cases hm : v ∈ coveredGrids L R selected
  · exact coveredGrids_mono L R (subset_selectClass L R candidates selected _) hm
  · have hselected : v ∈ selectClass L R candidates selected (v.1, v.2.1) :=
      Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hv, rfl, hm⟩)
    exact Finset.mem_biUnion.mpr ⟨v, hselected, (mem_gridNeighbors L R v v).mpr (Or.inl rfl)⟩

/-- The four passes used to select a disjoint batch from the current
improving vertices. -/
def selectParallelGrids (candidates : Finset (Vertex G)) : Finset (Vertex G) :=
  let s₀₀ := selectClass L R candidates ∅ (false, false)
  let s₀₁ := selectClass L R candidates s₀₀ (false, true)
  let s₁₀ := selectClass L R candidates s₀₁ (true, false)
  selectClass L R candidates s₁₀ (true, true)

set_option maxHeartbeats 600000 in
theorem selectParallelGrids_spec (candidates : Finset (Vertex G)) (hΔ : Fintype.card B = Fintype.card A) :
    let selected := selectParallelGrids L R candidates
    selected ⊆ candidates ∧ (selected : Set (Vertex G)).PairwiseDisjoint (gridFaces L R) ∧
      candidates.card ≤ (1 + 3 * Fintype.card A ^ 2) * selected.card := by
  dsimp only [selectParallelGrids]
  generalize e₀₀ : selectClass L R candidates ∅ (false, false) = s₀₀
  generalize e₀₁ : selectClass L R candidates s₀₀ (false, true) = s₀₁
  generalize e₁₀ : selectClass L R candidates s₀₁ (true, false) = s₁₀
  generalize e₁₁ : selectClass L R candidates s₁₀ (true, true) = s₁₁
  have h₀₁ : s₀₀ ⊆ s₀₁ := by simpa only [e₀₁] using subset_selectClass L R candidates s₀₀ (false, true)
  have h₁₀ : s₀₁ ⊆ s₁₀ := by simpa only [e₁₀] using subset_selectClass L R candidates s₀₁ (true, false)
  have h₁₁ : s₁₀ ⊆ s₁₁ := by simpa only [e₁₁] using subset_selectClass L R candidates s₁₀ (true, true)
  have hcover : candidates ⊆ coveredGrids L R s₁₁ := by
    rintro ⟨i, j, g⟩ hv
    cases i <;> cases j
    · have hc : (false, false, g) ∈ coveredGrids L R s₀₀ := by
        simpa only [e₀₀] using selectClass_covers L R candidates ∅ (v := (false, false, g)) hv
      exact coveredGrids_mono L R (h₀₁.trans (h₁₀.trans h₁₁)) hc
    · have hc : (false, true, g) ∈ coveredGrids L R s₀₁ := by
        simpa only [e₀₁] using selectClass_covers L R candidates s₀₀ (v := (false, true, g)) hv
      exact coveredGrids_mono L R (h₁₀.trans h₁₁) hc
    · have hc : (true, false, g) ∈ coveredGrids L R s₁₀ := by
        simpa only [e₁₀] using selectClass_covers L R candidates s₀₁ (v := (true, false, g)) hv
      exact coveredGrids_mono L R h₁₁ hc
    · simpa only [e₁₁] using selectClass_covers L R candidates s₁₀ (v := (true, true, g)) hv
  have hs₀₀ : s₀₀ ⊆ candidates := by
    simpa only [e₀₀] using selectClass_subset L R (Finset.empty_subset candidates) (false, false)
  have hs₀₁ : s₀₁ ⊆ candidates := by simpa only [e₀₁] using selectClass_subset L R hs₀₀ (false, true)
  have hs₁₀ : s₁₀ ⊆ candidates := by simpa only [e₁₀] using selectClass_subset L R hs₀₁ (true, false)
  have hsub : s₁₁ ⊆ candidates := by simpa only [e₁₁] using selectClass_subset L R hs₁₀ (true, true)
  have hd₀₀ : (s₀₀ : Set (Vertex G)).PairwiseDisjoint (gridFaces L R) := by
    simpa only [e₀₀] using selectClass_disjoint L R candidates ∅ (false, false) (by simp)
  have hd₀₁ : (s₀₁ : Set (Vertex G)).PairwiseDisjoint (gridFaces L R) := by
    simpa only [e₀₁] using selectClass_disjoint L R candidates s₀₀ (false, true) hd₀₀
  have hd₁₀ : (s₁₀ : Set (Vertex G)).PairwiseDisjoint (gridFaces L R) := by
    simpa only [e₁₀] using selectClass_disjoint L R candidates s₀₁ (true, false) hd₀₁
  have hdis : (s₁₁ : Set (Vertex G)).PairwiseDisjoint (gridFaces L R) := by
    simpa only [e₁₁] using selectClass_disjoint L R candidates s₁₀ (true, true) hd₁₀
  refine ⟨hsub, hdis, ?_⟩
  calc
    _ ≤ (coveredGrids L R s₁₁).card := Finset.card_le_card hcover
    _ ≤ ∑ v ∈ s₁₁, (gridNeighbors L R v).card := Finset.card_biUnion_le
    _ ≤ ∑ _ ∈ s₁₁, (1 + 3 * Fintype.card A ^ 2) := Finset.sum_le_sum (fun v _ => card_gridNeighbors_le L R v hΔ)
    _ = _ := by rw [Finset.sum_const_nat (fun _ _ => rfl), mul_comm]

/-- Grids reachable by at most the specified number of overlap steps. -/
def gridsWithin : ℕ → Vertex G → Finset (Vertex G)
  | 0, v => {v}
  | n + 1, v => (gridNeighbors L R v).biUnion (gridsWithin n)

omit [Fintype G] in
theorem gridsWithin_subset_succ (n : ℕ) {u v : Vertex G} (h : u ∈ gridNeighbors L R v) :
    gridsWithin L R n u ⊆ gridsWithin L R (n + 1) v := fun w hw => Finset.mem_biUnion.mpr ⟨u, h, hw⟩

theorem mem_gridsWithin_self (n : ℕ) (v : Vertex G) : v ∈ gridsWithin L R n v := by
  induction n with
  | zero => exact Finset.mem_singleton_self v
  | succ n ih => exact gridsWithin_subset_succ L R n ((mem_gridNeighbors L R v v).mpr (Or.inl rfl)) ih

theorem card_gridsWithin_le (n : ℕ) (v : Vertex G) (hΔ : Fintype.card B = Fintype.card A) :
    (gridsWithin L R n v).card ≤ (1 + 3 * Fintype.card A ^ 2) ^ n := by
  let H := 1 + 3 * Fintype.card A ^ 2
  induction n generalizing v with
  | zero => simp [gridsWithin]
  | succ n ih =>
    calc
      _ ≤ ∑ u ∈ gridNeighbors L R v, (gridsWithin L R n u).card := Finset.card_biUnion_le
      _ ≤ ∑ _ ∈ gridNeighbors L R v, H ^ n := Finset.sum_le_sum fun u _ => ih u
      _ = (gridNeighbors L R v).card * H ^ n := Finset.sum_const_nat (fun _ _ => rfl)
      _ ≤ H ^ (n + 1) := by
        rw [pow_succ']
        exact Nat.mul_le_mul_right _ (card_gridNeighbors_le L R v hΔ)

private theorem mem_coveredGrids_iff (selected : Finset (Vertex G)) (v : Vertex G) :
    v ∈ coveredGrids L R selected ↔ ∃ u ∈ gridNeighbors L R v, u ∈ selected := by
  have hsym (u : Vertex G) : v ∈ gridNeighbors L R u ↔ u ∈ gridNeighbors L R v := by
    rw [mem_gridNeighbors, mem_gridNeighbors, Finset.inter_comm]
    exact or_congr eq_comm Iff.rfl
  rw [coveredGrids, Finset.mem_biUnion]
  exact exists_congr fun u => and_comm.trans (and_congr (hsym u) Iff.rfl)

private theorem mem_selectClasses_congr (passes : List (Bool × Bool)) (c c' : Finset (Vertex G)) (v : Vertex G)
    (h : ∀ u ∈ gridsWithin L R passes.length v, u ∈ c ↔ u ∈ c') :
    (v ∈ passes.foldr (fun k selected => selectClass L R c selected k) ∅) ↔
      (v ∈ passes.foldr (fun k selected => selectClass L R c' selected k) ∅) := by
  induction passes generalizing v with
  | nil => rfl
  | cons k tail ih =>
    let s := tail.foldr (fun k selected => selectClass L R c selected k) ∅
    let s' := tail.foldr (fun k selected => selectClass L R c' selected k) ∅
    have hprev (u : Vertex G) (hu : u ∈ gridNeighbors L R v) : u ∈ s ↔ u ∈ s' :=
      ih u (fun w hw => h w (gridsWithin_subset_succ L R tail.length hu hw))
    have hself : v ∈ gridNeighbors L R v := (mem_gridNeighbors L R v v).mpr (Or.inl rfl)
    have hc := h v (mem_gridsWithin_self L R (tail.length + 1) v)
    have hcover : v ∈ coveredGrids L R s ↔ v ∈ coveredGrids L R s' := by
      rw [mem_coveredGrids_iff, mem_coveredGrids_iff]
      exact exists_congr fun u => and_congr_right (hprev u)
    change v ∈ selectClass L R c s k ↔ v ∈ selectClass L R c' s' k
    simp only [selectClass, Finset.mem_union, Finset.mem_filter, hprev v hself, hc, hcover]

/-- The decision at one grid depends only on candidates within four
overlap steps. -/
theorem mem_selectParallelGrids_congr (c c' : Finset (Vertex G)) (v : Vertex G)
    (h : ∀ u ∈ gridsWithin L R 4 v, u ∈ c ↔ u ∈ c') :
    v ∈ selectParallelGrids L R c ↔ v ∈ selectParallelGrids L R c' := by
  exact mem_selectClasses_congr L R [(true, true), (true, false), (false, true), (false, false)] c c' v h

end

end QLDPCEncoding.Tanner
