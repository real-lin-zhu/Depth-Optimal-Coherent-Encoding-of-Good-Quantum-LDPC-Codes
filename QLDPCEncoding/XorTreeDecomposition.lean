import QLDPCEncoding.XorWidth
import Mathlib.Combinatorics.SimpleGraph.Acyclic

/-!
# Transferring bag separators to the XOR signal graph

Removing bags removes every signal in their union. The connectedness of
the bags containing a surviving signal assigns it to a unique tree piece.
-/

namespace QLDPCEncoding

open QEC.Coding

noncomputable section

structure GraphTreeDecomposition {V : Type} (G : SimpleGraph V) (T : Type) where
  tree : SimpleGraph T
  isTree : tree.IsTree
  bag : T → Finset V
  place : V → T
  place_mem : ∀ v, v ∈ bag (place v)
  edge_bag : ∀ u v, G.Adj u v → ∃ t, u ∈ bag t ∧ v ∈ bag t
  runningIntersection : ∀ v t u, v ∈ bag t → v ∈ bag u →
    Relation.ReflTransGen (fun a b => tree.Adj a b ∧ v ∈ bag a ∧ v ∈ bag b) t u

namespace GraphTreeDecomposition

variable {V T K : Type} {G : SimpleGraph V} [DecidableEq V] [DecidableEq T]
    (D : GraphTreeDecomposition G T)

def deletedSignals (deleted : Finset T) : Finset V := deleted.biUnion D.bag

theorem bag_survives (deleted : Finset T) {v : V} (hv : v ∉ D.deletedSignals deleted) {t : T} (ht : v ∈ D.bag t) :
    t ∉ deleted := fun h => hv (Finset.mem_biUnion.mpr ⟨t, h, ht⟩)

theorem deletedSignals_card_le (deleted : Finset T) (w : ℕ) (hw : ∀ t, (D.bag t).card ≤ w + 1) :
    (D.deletedSignals deleted).card ≤ (w + 1) * deleted.card := by
  calc
    _ ≤ ∑ t ∈ deleted, (D.bag t).card := Finset.card_biUnion_le
    _ ≤ ∑ _t ∈ deleted, (w + 1) := Finset.sum_le_sum fun t _ => hw t
    _ = _ := by simp [nsmul_eq_mul, Nat.mul_comm]

private theorem piece_eq_of_surviving_bag (deleted : Finset T) (piece : T → K)
    (hpiece : ∀ a b, a ∉ deleted → b ∉ deleted → D.tree.Adj a b → piece a = piece b)
    {v : V} (hv : v ∉ D.deletedSignals deleted) {t u : T} (ht : v ∈ D.bag t) (hu : v ∈ D.bag u) :
    piece t = piece u := by
  have h := D.runningIntersection v t u ht hu
  induction h with
  | refl => rfl
  | tail _ hStep ih => exact (ih hStep.2.1).trans (hpiece _ _ (D.bag_survives deleted hv hStep.2.1)
      (D.bag_survives deleted hv hStep.2.2) hStep.1)

theorem survivingEdge_same_piece (deleted : Finset T) (piece : T → K)
    (hpiece : ∀ a b, a ∉ deleted → b ∉ deleted → D.tree.Adj a b → piece a = piece b)
    (u v : V) (hu : u ∉ D.deletedSignals deleted) (hv : v ∉ D.deletedSignals deleted) (hAdj : G.Adj u v) :
    piece (D.place u) = piece (D.place v) := by
  obtain ⟨t, h1, h2⟩ := D.edge_bag u v hAdj
  exact (D.piece_eq_of_surviving_bag deleted piece hpiece hu (D.place_mem u) h1).trans
    (D.piece_eq_of_surviving_bag deleted piece hpiece hv h2 (D.place_mem v))

end GraphTreeDecomposition

namespace XorSignalCircuit

variable {I O V J T K : Type} [Fintype I] [Fintype O] [Fintype V] [Fintype J] [Fintype K]
  [DecidableEq I] [DecidableEq O] [DecidableEq V] [DecidableEq J] [DecidableEq T] [DecidableEq K]
variable (C : XorSignalCircuit I O V)

/-- A weighted tree separator gives the manuscript's finite lower bound
on its deleted bag count times the maximum bag size. -/
theorem separator_card_le_bag_budget (W : Bits J →ₗ[Bit] Bits I) (D : GraphTreeDecomposition C.signalGraph T)
    (deleted : Finset T) (piece : T → K)
    (hpiece : ∀ a b, a ∉ deleted → b ∉ deleted → D.tree.Adj a b → piece a = piece b)
    (d s v L w : ℕ) (hL : 0 < L) (hv : v ≤ L) (hw : ∀ t, (D.bag t).card ≤ w + 1)
    (hs : ∀ k : K, (Finset.univ.filter fun o : O => D.place (C.output o) ∉ deleted ∧ piece (D.place (C.output o)) = k).card ≤ s)
    (hload : ∀ j, HammingWeight (W (Pi.single j 1)) ≤ v)
    (hd : ∀ z : Bits J, z ≠ 0 → d ≤ HammingWeight z + HammingWeight (C.outputMap (W z))) :
    min ((Fintype.card J) ⌈/⌉ (L.choose v)) (d - v * (Fintype.card O / L + s) - 1) ≤ (w + 1) * deleted.card := by
  let removed := D.deletedSignals deleted
  let assign := piece ∘ D.place
  have ho (k : K) : C.pieceOutputCount removed assign k ≤ s := by
    unfold pieceOutputCount
    refine (Finset.card_le_card ?_).trans (hs k)
    intro o ho
    obtain ⟨hm, hk⟩ := Finset.mem_filter.mp ho
    have hsurv : C.output o ∉ removed := (Finset.mem_filter.mp hm).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, D.bag_survives deleted hsurv (D.place_mem _), hk⟩
  exact (C.separator_card_lower_bound W removed assign (D.survivingEdge_same_piece deleted piece hpiece)
    d s v L hL hv ho hload hd).trans (D.deletedSignals_card_le deleted w hw)

end XorSignalCircuit

end

end QLDPCEncoding
