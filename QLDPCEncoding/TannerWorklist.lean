import QLDPCEncoding.LocalDescent
import QLDPCEncoding.TannerIndexedMoves
import QLDPCEncoding.TannerParallelMoves

/-!
# Indexed worklist for sequential mismatch descent

An improving move is tested on its own grid. A successful visit adds only
the grids that meet it to the worklist. Every potentially improving grid
is therefore visited before the algorithm stops.
-/

namespace QLDPCEncoding.Tanner

open QEC.Coding QEC.Coding.QuantumTanner

noncomputable section

variable {A B : Type} [Fintype A] [Fintype B]

abbrev LocalMove (CA : LinearCode Bit A) (CB : LinearCode Bit B) :=
  (columnCode (B := B) CA).carrier × (rowCode (A := A) CB).carrier

theorem exists_exhaustive_localMove_order (CA : LinearCode Bit A) (CB : LinearCode Bit B) :
    ∃ order : List (LocalMove CA CB), ∀ m, m ∈ order := by
  classical
  let _ : Fintype (LocalMove CA CB) := Fintype.ofFinite _
  exact ⟨Finset.univ.toList, fun m => Finset.mem_toList.mpr (Finset.mem_univ m)⟩

variable {CA : LinearCode Bit A} {CB : LinearCode Bit B}

private def isLocalImprovement (w : Bits (A × B)) (m : LocalMove CA CB) : Bool :=
  decide (HammingWeight (w + (m.1.val + m.2.val)) < HammingWeight w)

/-- The fixed lookup table on the possible visible words of one grid. -/
def localMoveTable (order : List (LocalMove CA CB)) (w : Bits (A × B)) : Option (LocalMove CA CB) :=
  order.find? (isLocalImprovement w)

variable {G : Type} [Group G] [DecidableEq A] [DecidableEq B] [DecidableEq G]
  (L : PairedLabels A G) (R : PairedLabels B G)

def moveAtVertex (v : Vertex G) (m : LocalMove CA CB) : VertexMove (G := G) CA CB := ⟨v, m.1, m.2⟩

def firstLocalImprovement (order : List (LocalMove CA CB)) (z : Bits (Face A B G)) (v : Vertex G) :
    Option (LocalMove CA CB) := localMoveTable order (restrictCorner L R v z)

theorem firstLocalImprovement_some [Fintype G] {order : List (LocalMove CA CB)} {z : Bits (Face A B G)}
    {v : Vertex G} {m : LocalMove CA CB} (h : firstLocalImprovement L R order z v = some m) :
    HammingWeight (z + (moveAtVertex v m).effect L R) < HammingWeight z := by
  have hl := List.find?_some (p := isLocalImprovement (restrictCorner L R v z)) h
  exact (cornerImproves_iff L R v z (m.1.val + m.2.val)).mpr (of_decide_eq_true hl)

private theorem firstLocalImprovement_none [Fintype G] {order : List (LocalMove CA CB)} (hwhole : ∀ m, m ∈ order)
    {z : Bits (Face A B G)} {v : Vertex G} (h : firstLocalImprovement L R order z v = none) :
    v ∉ improvingVertices L R CA CB z := by
  intro hv
  obtain ⟨w, hw, himp⟩ := (mem_improvingVertices L R).mp hv
  obtain ⟨c, hc, r, hr, he⟩ := Submodule.mem_sup.mp hw
  let d : LocalMove CA CB := (⟨c, hc⟩, ⟨r, hr⟩)
  have hl : HammingWeight (restrictCorner L R v z + (c + r)) < HammingWeight (restrictCorner L R v z) := by
    rw [he]
    exact (cornerImproves_iff L R v z w).mp himp
  have hd : isLocalImprovement (restrictCorner L R v z) d = true := decide_eq_true hl
  have hn := (List.find?_eq_none.mp (show order.find? (isLocalImprovement (restrictCorner L R v z)) = none from h)) d (hwhole d)
  rw [hd] at hn
  exact hn rfl

structure WorklistTrace (Move : Type) where
  moves : List Move
  visits : ℕ

/-- Visit one grid at a time and put the affected grids at the front of the worklist. -/
def descendWorklist [Fintype G] (order : List (LocalMove CA CB)) (z : Bits (Face A B G)) (todo : List (Vertex G)) :
    WorklistTrace (VertexMove (G := G) CA CB) :=
  match todo with
  | [] => ⟨[], 0⟩
  | v :: tail =>
    match hd : firstLocalImprovement L R order z v with
    | none =>
      let r := descendWorklist order z tail
      ⟨r.moves, r.visits + 1⟩
    | some d =>
      let m := moveAtVertex v d
      let r := descendWorklist order (m.indexedEffect L R z) ((gridNeighbors L R v).toList ++ tail)
      ⟨m :: r.moves, r.visits + 1⟩
termination_by (HammingWeight z, todo.length)
decreasing_by
  · apply Prod.Lex.right
    simp
  · apply Prod.Lex.left
    rw [VertexMove.indexedEffect_eq]
    exact firstLocalImprovement_some L R hd

variable [Fintype G]

/-- The worklist ends at a local minimum and charges each new visit to a
successful move on an intersecting grid. -/
theorem descendWorklist_spec (order : List (LocalMove CA CB)) (hwhole : ∀ m, m ∈ order)
    (z : Bits (Face A B G)) (todo : List (Vertex G))
    (hvalid : ∀ v ∈ improvingVertices L R CA CB z, v ∈ todo) (hΔ : Fintype.card B = Fintype.card A) :
    let r := descendWorklist L R order z todo
    let final := LocalDescent.run (fun m => m.effect L R) r.moves z
    r.moves.length + HammingWeight final ≤ HammingWeight z ∧
      improvingVertices L R CA CB final = ∅ ∧
      r.visits ≤ todo.length + (1 + 3 * Fintype.card A ^ 2) * r.moves.length := by
  dsimp only
  cases todo with
  | nil =>
    rw [descendWorklist]
    have hnil : improvingVertices L R CA CB z = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro v hv
      exact List.not_mem_nil (hvalid v hv)
    simp [LocalDescent.run, hnil]
  | cons v tail =>
    rw [descendWorklist]
    split
    · rename_i hf
      have hnot := firstLocalImprovement_none L R hwhole hf
      have htail : ∀ u ∈ improvingVertices L R CA CB z, u ∈ tail := by
        intro u hu
        rcases List.mem_cons.mp (hvalid u hu) with rfl | he
        · exact (hnot hu).elim
        · exact he
      obtain ⟨hdrop, hstop, hcount⟩ := descendWorklist_spec order hwhole z tail htail hΔ
      exact ⟨hdrop, hstop, by simp only [List.length_cons]; omega⟩
    · rename_i d hf
      simp only [VertexMove.indexedEffect_eq]
      let m := moveAtVertex v d
      let next := (gridNeighbors L R v).toList ++ tail
      let z' := z + m.effect L R
      have hlocal := firstLocalImprovement_some L R hf
      have hnext : ∀ u ∈ improvingVertices L R CA CB z', u ∈ next := by
        intro u hu
        by_cases hm : u ∈ gridNeighbors L R v
        · exact List.mem_append_left tail (Finset.mem_toList.mpr hm)
        · have hold := (improving_afterMove_iff_of_notNeighbor L R m z u hm).mp hu
          rcases List.mem_cons.mp (hvalid u hold) with he | he
          · exact (hm ((mem_gridNeighbors L R v u).mpr (Or.inl he))).elim
          · exact List.mem_append_right _ he
      obtain ⟨hdrop, hstop, hcount⟩ := descendWorklist_spec order hwhole z' next hnext hΔ
      let result := descendWorklist L R order z' next
      refine ⟨?_, hstop, ?_⟩
      · change result.moves.length + HammingWeight (LocalDescent.run (fun m => m.effect L R) result.moves z') ≤
          HammingWeight z' at hdrop
        change HammingWeight z' < HammingWeight z at hlocal
        simp only [List.length_cons, LocalDescent.run, List.foldl_cons]
        change result.moves.length + 1 + HammingWeight (LocalDescent.run (fun m => m.effect L R) result.moves z') ≤ _
        omega
      · have hb := card_gridNeighbors_le L R v hΔ
        change result.visits ≤ ((gridNeighbors L R v).toList ++ tail).length +
          (1 + 3 * Fintype.card A ^ 2) * result.moves.length at hcount
        change result.visits + 1 ≤ (v :: tail).length + (1 + 3 * Fintype.card A ^ 2) * (result.moves.length + 1)
        rw [List.length_append, Finset.length_toList] at hcount
        rw [List.length_cons, Nat.mul_succ]
        omega
termination_by (HammingWeight z, todo.length)
decreasing_by
  · apply Prod.Lex.right
    have he : todo = v :: tail := by assumption
    rw [he, List.length_cons]
    exact Nat.lt_succ_self _
  · apply Prod.Lex.left
    exact hlocal

def worklistCorrection (order : List (LocalMove CA CB)) (side : Bool) (p₀ p₁ : Bits (Face A B G)) : Bits (Face A B G) :=
  let trace := descendWorklist L R order (p₀ + p₁) Finset.univ.toList
  LocalDescent.run (fun m => m.readout L R side) trace.moves p₀

/-- The full worklist scans at most a fixed number of grids per physical face. -/
theorem descendWorklist_visits_le [Nonempty A] [Nonempty B] (order : List (LocalMove CA CB))
    (hwhole : ∀ m, m ∈ order) (z : Bits (Face A B G)) (hΔ : Fintype.card B = Fintype.card A) :
    (descendWorklist L R order z Finset.univ.toList).visits ≤ (5 + 3 * Fintype.card A ^ 2) * Fintype.card (Face A B G) := by
  let todo : List (Vertex G) := Finset.univ.toList
  let trace := descendWorklist L R order z todo
  have hvalid (v : Vertex G) : v ∈ todo := Finset.mem_toList.mpr (Finset.mem_univ v)
  obtain ⟨hdrop, _, hvisits⟩ := descendWorklist_spec L R order hwhole z todo (fun v _ => hvalid v) hΔ
  have hword : HammingWeight z ≤ Fintype.card (Face A B G) := Finset.card_le_univ (hammingSupport z)
  have hmoves : trace.moves.length ≤ Fintype.card (Face A B G) := (Nat.le_add_right _ _).trans (hdrop.trans hword)
  have hg : Fintype.card G ≤ Fintype.card (Face A B G) := by
    simp only [Face, Fintype.card_prod, ← Nat.mul_assoc]
    have hab : 1 ≤ Fintype.card A * Fintype.card B := Nat.mul_pos Fintype.card_pos Fintype.card_pos
    simpa only [Nat.one_mul] using Nat.mul_le_mul_right (Fintype.card G) hab
  have hv : todo.length ≤ 4 * Fintype.card (Face A B G) := by
    have hV : Fintype.card (Vertex G) = 4 * Fintype.card G := by
      simp only [Vertex, Fintype.card_prod, Fintype.card_bool, ← Nat.mul_assoc]
    rw [show todo = Finset.univ.toList from rfl, Finset.length_toList, Finset.card_univ, hV]
    exact Nat.mul_le_mul_left 4 hg
  calc
    _ ≤ todo.length + (1 + 3 * Fintype.card A ^ 2) * trace.moves.length := hvisits
    _ ≤ 4 * Fintype.card (Face A B G) + (1 + 3 * Fintype.card A ^ 2) * Fintype.card (Face A B G) :=
      Nat.add_le_add hv (Nat.mul_le_mul_left _ hmoves)
    _ = _ := by ring

end

end QLDPCEncoding.Tanner
