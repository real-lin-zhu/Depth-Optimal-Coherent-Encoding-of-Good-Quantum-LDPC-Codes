import QLDPCEncoding.SystematicLine

/-!
# Local label layout of a native inverse

The two pivot embeddings determine the input labels, the workspace banks
and the Hadamard sites. They can be stored as finite data at fixed local
parameters and used with any group address type.
-/

namespace QLDPCEncoding

structure NativePivotLayout (A J : Type) where
  first : J ↪ A
  second : J ↪ A
  disjoint : ∀ j, second j ∉ Set.range first

namespace NativePivotLayout

variable {A J : Type} [Fintype J] (P : NativePivotLayout A J)

def pivotLabels (side : Bool) : Finset A :=
  Finset.univ.map (if side then P.second else P.first)

variable [Fintype A] [DecidableEq A]

def inputLabels : Finset A := Finset.univ \ Finset.univ.map P.second

theorem inputLabels_card : Fintype.card (↥P.inputLabels) = Fintype.card A - Fintype.card J := by
  rw [Fintype.card_coe P.inputLabels, inputLabels,
    Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_map]
  simp only [Finset.card_univ]

end NativePivotLayout

variable {A J G : Type} [Group G] [Fintype A] [Fintype J] [DecidableEq A] [DecidableEq J]
  {L : PairedLabels A G} {H : Matrix J A Bit}

def SystematicNativePivot.layout (P : SystematicNativePivot L H) : NativePivotLayout A J :=
  ⟨P.first, P.second, P.disjoint⟩

end QLDPCEncoding
