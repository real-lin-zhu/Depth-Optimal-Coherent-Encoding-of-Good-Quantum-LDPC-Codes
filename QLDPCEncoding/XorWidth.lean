import QLDPCEncoding.SparseLoadPacking
import QLDPCEncoding.XorSignalCut

/-!
# Separator lower bound for sparse loads

The pieces may be any partition of surviving signals with no crossing
wires. A small union of pieces captures many loads and bounds their
outputs through the deleted signals.
-/

namespace QLDPCEncoding

open QEC.Coding

noncomputable section

namespace XorSignalCircuit

variable {I O V J P : Type} [Fintype I] [Fintype O] [Fintype V] [Fintype J] [Fintype P]
  [DecidableEq I] [DecidableEq O] [DecidableEq V] [DecidableEq J] [DecidableEq P]
variable (C : XorSignalCircuit I O V)

def survivingOutputs (removed : Finset V) : Finset O :=
  Finset.univ.filter fun j => C.output j ∉ removed

def pieceOutputCount (removed : Finset V) (piece : V → P) (p : P) : ℕ :=
  ((C.survivingOutputs removed).filter fun j => piece (C.output j) = p).card

/-- Pack the pieces of a signal separation. Deleted inputs are available
to every captured load, and deleted outputs are counted in the cut. -/
theorem exists_sparseLoadCut (W : Bits J →ₗ[Bit] Bits I) (removed : Finset V)
    (piece : V → P) (hpiece : ∀ u v, u ∉ removed → v ∉ removed → C.signalGraph.Adj u v → piece u = piece v)
    (s v L : ℕ) (hL : 0 < L) (hv : v ≤ L)
    (hs : ∀ p, C.pieceOutputCount removed piece p ≤ s)
    (hload : ∀ j, HammingWeight (W (Pi.single j 1)) ≤ v) :
    ∃ (chosen : Finset V) (loads : Finset J), C.Separates chosen removed ∧
      (Fintype.card J) ⌈/⌉ (L.choose v) ≤ loads.card ∧
      (C.cutOutputs chosen).card ≤ v * (Fintype.card O / L + s) ∧
      ∀ j ∈ loads, ∀ i ∉ C.cutInputs chosen removed, W (Pi.single j 1) i = 0 := by
  classical
  let out := C.survivingOutputs removed
  let weight := C.pieceOutputCount removed piece
  let support (j : J) := ((hammingSupport (W (Pi.single j 1))).filter fun i => C.input i ∉ removed).image
    (piece ∘ C.input)
  have hwt : (∑ p : P, weight p) ≤ Fintype.card O := by
    change (∑ p ∈ Finset.univ, (out.filter fun j => piece (C.output j) = p).card) ≤ _
    rw [Finset.sum_card_fiberwise_eq_card_filter]
    simpa using out.card_le_univ
  have hsup (j : J) : (support j).card ≤ v :=
    Finset.card_image_le.trans (Finset.card_filter_le _ _ |>.trans (hload j))
  obtain ⟨assign, bins, _, hbins, hcount⟩ := pack_sparse_loads Finset.univ weight support hL hv
    (fun p _ => hs p) hwt hsup
  let chosen := (Finset.univ : Finset V).filter fun u => u ∉ removed ∧ assign (piece u) ∈ bins
  let loads := (Finset.univ : Finset J).filter fun j => (support j).image assign ⊆ bins
  refine ⟨chosen, loads, ?_, hcount, ?_, ?_⟩
  · intro u hu hu' w hw hw' hAdj
    have hc := ((Finset.mem_filter.mp hu).2).2
    exact hw (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw', (hpiece u w hu' hw' hAdj) ▸ hc⟩)
  · have he : C.cutOutputs chosen = (out.filter fun j => assign (piece (C.output j)) ∈ bins) := by
      ext j
      simp [cutOutputs, chosen, out, survivingOutputs]
    have hbin (b : Fin L) : binWeight Finset.univ weight assign b =
        (out.filter fun j => assign (piece (C.output j)) = b).card := by
      rw [binWeight, ← Finset.sum_filter]
      change (∑ p ∈ (Finset.univ.filter fun p => assign p = b),
        (out.filter fun j => piece (C.output j) = p).card) = _
      rw [Finset.sum_card_fiberwise_eq_card_filter]
      simp
    rw [he, ← Finset.sum_card_fiberwise_eq_card_filter out bins (fun j => assign (piece (C.output j)))]
    simp_rw [← hbin]
    exact hbins
  · intro j hj i hi
    by_contra hz
    have hd : C.input i ∉ removed := fun h => hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr h⟩)
    have hmem : i ∈ hammingSupport (W (Pi.single j 1)) := by simp [hammingSupport, hz]
    have hp : piece (C.input i) ∈ support j :=
      Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨hmem, hd⟩, rfl⟩
    have hb : assign (piece (C.input i)) ∈ bins := (Finset.mem_filter.mp hj).2 (Finset.mem_image_of_mem _ hp)
    have hc : C.input i ∈ chosen := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hd, hb⟩
    exact hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl hc⟩)

/-- The manuscript's finite separator inequality for a circuit whose
systematic words all have distance at least `d`. -/
theorem separator_card_lower_bound (W : Bits J →ₗ[Bit] Bits I) (removed : Finset V)
    (piece : V → P) (hpiece : ∀ u v, u ∉ removed → v ∉ removed → C.signalGraph.Adj u v → piece u = piece v)
    (d s v L : ℕ) (hL : 0 < L) (hv : v ≤ L)
    (hs : ∀ p, C.pieceOutputCount removed piece p ≤ s)
    (hload : ∀ j, HammingWeight (W (Pi.single j 1)) ≤ v)
    (hd : ∀ z : Bits J, z ≠ 0 → d ≤ HammingWeight z + HammingWeight (C.outputMap (W z))) :
    min ((Fintype.card J) ⌈/⌉ (L.choose v)) (d - v * (Fintype.card O / L + s) - 1) ≤ removed.card := by
  obtain ⟨chosen, loads, hsep, hsize, hout, hcap⟩ := C.exists_sparseLoadCut W removed piece hpiece s v L hL hv hs hload
  exact (min_le_min hsize (by omega)).trans
    ((cutRank_lower_bound C.outputMap W (C.cutInputs chosen removed) (C.cutOutputs chosen) loads d hcap hd).trans
      (C.cutRank_le_removed chosen removed hsep))

end XorSignalCircuit

end

end QLDPCEncoding
