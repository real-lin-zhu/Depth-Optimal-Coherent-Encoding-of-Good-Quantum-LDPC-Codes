import QLDPCEncoding.SparseLayers
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# Matching schedules for binary additions

The support of a binary matrix is a bipartite graph on the target and
control registers. Greedy edge coloring uses at most twice the maximum
degree minus one colors and emits each nonzero entry exactly once.
-/

namespace QLDPCEncoding

private structure EdgeColoring {I J : Type*} (edges : Finset (J × I)) (colors : ℕ) where
  color : J × I → ℕ
  bounded : ∀ e ∈ edges, color e < colors
  separates : ∀ e ∈ edges, ∀ f ∈ edges, e ≠ f →
    (e.1 = f.1 ∨ e.2 = f.2) → color e ≠ color f

section Coloring

variable {I J : Type*} [DecidableEq I] [DecidableEq J]

private theorem exists_edgeColoring (edges : Finset (J × I)) (b : ℕ)
    (ht : ∀ j, (edges.filter fun e => e.1 = j).card ≤ b)
    (hc : ∀ i, (edges.filter fun e => e.2 = i).card ≤ b) :
    Nonempty (EdgeColoring edges (2 * b - 1)) := by
  induction edges using Finset.induction_on with
  | empty => exact ⟨⟨fun _ => 0, by simp, by simp⟩⟩
  | @insert e edges he ih =>
    have sub := Finset.subset_insert e edges
    obtain ⟨c⟩ := ih
      (fun j => (Finset.card_le_card (Finset.filter_subset_filter _ sub)).trans (ht j))
      (fun i => (Finset.card_le_card (Finset.filter_subset_filter _ sub)).trans (hc i))
    let targets := edges.filter fun f => f.1 = e.1
    let controls := edges.filter fun f => f.2 = e.2
    have ht' : targets.card < b := by
      have h := ht e.1
      rw [Finset.filter_insert, if_pos rfl, Finset.card_insert_of_notMem] at h
      · exact h
      · exact fun hh => he (Finset.mem_filter.mp hh).1
    have hc' : controls.card < b := by
      have h := hc e.2
      rw [Finset.filter_insert, if_pos rfl, Finset.card_insert_of_notMem] at h
      · exact h
      · exact fun hh => he (Finset.mem_filter.mp hh).1
    let used := targets.image c.color ∪ controls.image c.color
    have hu : used.card < (Finset.range (2 * b - 1)).card := by
      rw [Finset.card_range]
      calc
        used.card ≤ (targets.image c.color).card + (controls.image c.color).card :=
          Finset.card_union_le _ _
        _ ≤ targets.card + controls.card := Nat.add_le_add Finset.card_image_le Finset.card_image_le
        _ < 2 * b - 1 := by omega
    obtain ⟨k, hk, hfresh⟩ := Finset.exists_mem_notMem_of_card_lt_card hu
    have hsep (f : J × I) (hf : f ∈ edges) (h : e.1 = f.1 ∨ e.2 = f.2) : k ≠ c.color f := by
      intro hcolor
      apply hfresh
      rw [hcolor]
      rcases h with h | h
      · exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hf, h.symm⟩))
      · exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hf, h.symm⟩))
    refine ⟨⟨Function.update c.color e k, ?_, ?_⟩⟩
    · intro f hf
      rcases Finset.mem_insert.mp hf with rfl | hf
      · simpa only [Function.update_self] using Finset.mem_range.mp hk
      · rw [Function.update_of_ne (ne_of_mem_of_not_mem hf he)]
        exact c.bounded f hf
    · intro f hf g hg hne hadj
      rcases Finset.mem_insert.mp hf with hfe | hfs
      · subst f
        have hg' := (Finset.mem_insert.mp hg).resolve_left hne.symm
        simpa only [Function.update_self, Function.update_of_ne hne.symm] using hsep g hg' hadj
      · rcases Finset.mem_insert.mp hg with hge | hgs
        · subst g
          have h := hsep f hfs (hadj.elim (fun h => Or.inl h.symm) (fun h => Or.inr h.symm))
          simpa only [Function.update_self, Function.update_of_ne hne] using h.symm
        · simp only [Function.update_of_ne (ne_of_mem_of_not_mem hfs he),
            Function.update_of_ne (ne_of_mem_of_not_mem hgs he)]
          exact c.separates f hfs g hgs hne hadj

private def EdgeColoring.matching {edges : Finset (J × I)} {d : ℕ}
    (c : EdgeColoring edges d) (k : ℕ) : Matching I J where
  edges := edges.filter fun e => c.color e = k
  targets := by
    intro e he f hf hef
    obtain ⟨he', hce⟩ := Finset.mem_filter.mp he
    obtain ⟨hf', hcf⟩ := Finset.mem_filter.mp hf
    by_contra h
    exact (c.separates e he' f hf' h (Or.inl hef)) (hce.trans hcf.symm)
  controls := by
    intro e he f hf hef
    obtain ⟨he', hce⟩ := Finset.mem_filter.mp he
    obtain ⟨hf', hcf⟩ := Finset.mem_filter.mp hf
    by_contra h
    exact (c.separates e he' f hf' h (Or.inr hef)) (hce.trans hcf.symm)

private noncomputable def EdgeColoring.layers {edges : Finset (J × I)} {d : ℕ}
    (c : EdgeColoring edges d) : SparseLayers I J :=
  (Finset.range d).toList.map c.matching

private theorem EdgeColoring.layers_gateCount {edges : Finset (J × I)} {d : ℕ}
    (c : EdgeColoring edges d) : c.layers.gateCount = edges.card := by
  unfold EdgeColoring.layers SparseLayers.gateCount
  rw [List.map_map]
  rw [← List.sum_toFinset _ (Finset.range d).nodup_toList, Finset.toList_toFinset]
  exact (Finset.card_eq_sum_card_fiberwise fun e he => Finset.mem_range.mpr (c.bounded e he)).symm

private theorem sparseLayers_sum_apply (ms : SparseLayers I J) (x : Bits I) (j : J) :
    ms.linear x j = (ms.map fun m => m.linear x j).sum := by
  induction ms with
  | nil => rfl
  | cons m ms ih => simpa [SparseLayers.linear] using congrArg (m.linear x j + ·) ih

private theorem EdgeColoring.layers_apply {edges : Finset (J × I)} {d : ℕ}
    (c : EdgeColoring edges d) (x : Bits I) (j : J) :
    c.layers.linear x j = ∑ e ∈ edges, if e.1 = j then x e.2 else 0 := by
  rw [sparseLayers_sum_apply, EdgeColoring.layers, List.map_map]
  rw [← List.sum_toFinset _ (Finset.range d).nodup_toList, Finset.toList_toFinset]
  exact Finset.sum_fiberwise_of_maps_to (fun e he => Finset.mem_range.mpr (c.bounded e he))
    (fun e => if e.1 = j then x e.2 else 0)

end Coloring

section Matrices

variable {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

def matrixEdges (B : Matrix J I Bit) : Finset (J × I) :=
  Finset.univ.filter fun e => B e.1 e.2 ≠ 0

/-- The number of nonzero entries in the binary matrix. -/
def matrixWeight (B : Matrix J I Bit) : ℕ := (matrixEdges B).card

/-- The maximum of all row and column weights in the binary matrix. -/
def matrixWireDegree (B : Matrix J I Bit) : ℕ :=
  max (Finset.univ.sup fun j => ((matrixEdges B).filter fun e => e.1 = j).card)
      (Finset.univ.sup fun i => ((matrixEdges B).filter fun e => e.2 = i).card)

def matrixLayerBound (B : Matrix J I Bit) : ℕ := 2 * matrixWireDegree B - 1

private noncomputable def matrixColoring (B : Matrix J I Bit) :
    EdgeColoring (matrixEdges B) (matrixLayerBound B) := by
  apply Nonempty.some
  apply exists_edgeColoring
  · intro j
    unfold matrixWireDegree
    exact (Finset.le_sup (f := fun k => ((matrixEdges B).filter fun e => e.1 = k).card)
      (Finset.mem_univ j)).trans (le_max_left _ _)
  · intro i
    unfold matrixWireDegree
    exact (Finset.le_sup (f := fun k => ((matrixEdges B).filter fun e => e.2 = k).card)
      (Finset.mem_univ i)).trans (le_max_right _ _)

namespace SparseLayers

/-- One layer per greedy color of the matrix support. -/
noncomputable def ofMatrix (B : Matrix J I Bit) : SparseLayers I J := (matrixColoring B).layers

@[simp] theorem gateCount_ofMatrix (B : Matrix J I Bit) :
    (ofMatrix B).gateCount = matrixWeight B := (matrixColoring B).layers_gateCount

@[simp] theorem length_ofMatrix (B : Matrix J I Bit) :
    (ofMatrix B).length = matrixLayerBound B := by
  simp [ofMatrix, EdgeColoring.layers, Finset.length_toList]

@[simp] theorem linear_ofMatrix (B : Matrix J I Bit) : (ofMatrix B).linear = B.mulVecLin := by
  apply LinearMap.ext
  intro x
  funext j
  rw [ofMatrix, EdgeColoring.layers_apply]
  calc
    _ = ∑ e : J × I, if e.1 = j then B e.1 e.2 * x e.2 else 0 := by
      rw [matrixEdges, Finset.sum_filter]
      refine Finset.sum_congr rfl fun e _ => ?_
      by_cases h : B e.1 e.2 = 0
      · simp [h]
      · have hb : ∀ a : Bit, a = 0 ∨ a = 1 := by decide
        simp [(hb (B e.1 e.2)).resolve_left h]
    _ = _ := by
      rw [Fintype.sum_prod_type, Finset.sum_eq_single j]
      · simp [Matrix.mulVec, dotProduct]
      · intro k _ hk
        simp [hk]
      · simp

end SparseLayers

end Matrices

end QLDPCEncoding
