import QLDPCEncoding.SparseLayers
import QEC.Coding.Core.Definitions

/-!
# Row and column weights of matching layers
-/

namespace QLDPCEncoding

open QEC.Coding

variable {I J : Type*} [DecidableEq I] [DecidableEq J]

private theorem Matching.mem_edges_of_single_ne_zero (m : Matching I J) (i : I) (j : J)
    (h : m.linear (Pi.single i (1 : Bit)) j ≠ 0) : (j, i) ∈ m.edges := by
  by_contra hMissing
  apply h
  rw [Matching.linear_apply]
  apply Finset.sum_eq_zero
  rintro ⟨t, s⟩ hs
  by_cases ht : t = j
  · subst t
    have hne : s ≠ i := fun hsi => hMissing (hsi ▸ hs)
    simp [hne]
  · simp [ht]

private theorem Matching.column_weight_le_one [Fintype J] (m : Matching I J) (i : I) :
    HammingWeight (m.linear (Pi.single i (1 : Bit))) ≤ 1 := by
  apply Finset.card_le_one.mpr
  intro j hj k hk
  simp only [hammingSupport, Finset.mem_filter, Finset.mem_univ, true_and] at hj hk
  exact congrArg Prod.fst (m.controls
    (m.mem_edges_of_single_ne_zero i j hj) (m.mem_edges_of_single_ne_zero i k hk) rfl)

private theorem Matching.row_weight_le_one [Fintype I] (m : Matching I J) (j : J) :
    HammingWeight (fun i => m.linear (Pi.single i (1 : Bit)) j) ≤ 1 := by
  apply Finset.card_le_one.mpr
  intro i hi k hk
  simp only [hammingSupport, Finset.mem_filter, Finset.mem_univ, true_and] at hi hk
  exact congrArg Prod.snd (m.targets
    (m.mem_edges_of_single_ne_zero i j hi) (m.mem_edges_of_single_ne_zero k j hk) rfl)

/-- A source wire has at most one target per matching. -/
theorem SparseLayers.column_weight_le_length [Fintype J] (layers : SparseLayers I J) (i : I) :
    HammingWeight (layers.linear (Pi.single i (1 : Bit))) ≤ layers.length := by
  induction layers with
  | nil => simp [SparseLayers.linear, HammingWeight, hammingSupport]
  | cons m ms ih =>
    change HammingWeight (m.linear (Pi.single i 1) + SparseLayers.linear ms (Pi.single i 1)) ≤ ms.length + 1
    exact (HammingWeight_add_le _ _).trans ((Nat.add_le_add (m.column_weight_le_one i) ih).trans_eq (Nat.add_comm _ _))

/-- A target wire reads at most one source per matching. -/
theorem SparseLayers.row_weight_le_length [Fintype I] (layers : SparseLayers I J) (j : J) :
    HammingWeight (fun i => layers.linear (Pi.single i (1 : Bit)) j) ≤ layers.length := by
  induction layers with
  | nil => simp [SparseLayers.linear, HammingWeight, hammingSupport]
  | cons m ms ih =>
    change HammingWeight ((fun i => m.linear (Pi.single i (1 : Bit)) j) +
      (fun i => SparseLayers.linear ms (Pi.single i (1 : Bit)) j)) ≤ ms.length + 1
    exact (HammingWeight_add_le _ _).trans ((Nat.add_le_add (m.row_weight_le_one j) ih).trans_eq (Nat.add_comm _ _))

end QLDPCEncoding
