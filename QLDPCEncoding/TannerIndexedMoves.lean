import QLDPCEncoding.IndexedWord
import QLDPCEncoding.TannerGridConflicts
import QLDPCEncoding.TannerMoves

/-!
# Indexed updates of the two decoder words

Both updates visit the listed faces of one grid. Adding the patch to the
whole word has exactly the same effect as these coordinate updates.
-/

namespace QLDPCEncoding.Tanner

open QEC.Coding

noncomputable section

variable {A B G : Type} [Group G] [Fintype A] [Fintype B] [Fintype G]
  [DecidableEq A] [DecidableEq B] [DecidableEq G]
  (L : PairedLabels A G) (R : PairedLabels B G) {CA : LinearCode Bit A} {CB : LinearCode Bit B}

theorem extendCorner_zero_off_grid (p : Face A B G) (v : Vertex G) (hp : p ∉ gridFaces L R v) (w : Bits (A × B)) :
    extendCorner L R v w p = 0 := by
  by_contra hn
  exact hp (hammingSupport_extendCorner_subset_grid L R v w (Finset.mem_filter.mpr ⟨Finset.mem_univ p, hn⟩))

namespace VertexMove

variable (m : VertexMove (G := G) CA CB)

theorem effect_zero_off_grid {p : Face A B G} (hp : p ∉ gridFaces L R m.vertex) : m.effect L R p = 0 :=
  extendCorner_zero_off_grid L R p m.vertex hp _

theorem readout_zero_off_grid (side : Bool) {p : Face A B G} (hp : p ∉ gridFaces L R m.vertex) : m.readout L R side p = 0 := by
  simp [readout, extendCorner_zero_off_grid L R p m.vertex hp]

def indexedEffect (z : Bits (Face A B G)) : Bits (Face A B G) :=
  indexedWordAdd (m.effect L R) (gridFaces L R m.vertex).toList z

def indexedReadout (side : Bool) (r : Bits (Face A B G)) : Bits (Face A B G) :=
  indexedWordAdd (m.readout L R side) (gridFaces L R m.vertex).toList r

theorem indexedEffect_eq (z : Bits (Face A B G)) : m.indexedEffect L R z = z + m.effect L R :=
  indexedWordAdd_eq_add _ _ (gridFaces L R m.vertex).nodup_toList z
    (fun p hp => m.effect_zero_off_grid L R (fun h => hp (Finset.mem_toList.mpr h)))

theorem indexedReadout_eq (side : Bool) (r : Bits (Face A B G)) : m.indexedReadout L R side r = r + m.readout L R side :=
  indexedWordAdd_eq_add _ _ (gridFaces L R m.vertex).nodup_toList r
    (fun p hp => m.readout_zero_off_grid L R side (fun h => hp (Finset.mem_toList.mpr h)))

end VertexMove

end

end QLDPCEncoding.Tanner
