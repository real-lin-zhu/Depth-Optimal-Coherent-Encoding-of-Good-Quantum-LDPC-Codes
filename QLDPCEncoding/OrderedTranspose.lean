import QLDPCEncoding.OrderedSites
import QLDPCEncoding.OrderedFamily

namespace QLDPCEncoding.BorrowedReadout
open AdditiveFFT

variable {I J W : Type} (i : VisitOrder I) (j : VisitOrder J)
    (ls : List (List (CNOT (Bank I J W))))

def orderedCircuit :=
  let a := CNOT.embedLayers place ls ++ [localCopy readout j.items] ++
    CNOT.embedLayers place (CNOT.reverseLayers ls)
  let b := [localCopy load i.items]
  b ++ a ++ b ++ a

variable [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J] [DecidableEq W]

theorem orderedCircuit_spec (hv : CNOT.ValidLayers ls) :
    let z := orderedCircuit i j ls
    CNOT.ValidLayers z ∧
      z.flatten.length = 4*ls.flatten.length + 2*Fintype.card I + 2*Fintype.card J ∧
      z.length = 4*ls.length + 4 ∧
      ∀ v, CNOT.run z.flatten v = CNOT.run (circuit ls).flatten v := by
  obtain ⟨vi,li,ri⟩ := localCopy_spec (load (J := J) (W := W)) i.items ⟨i.unique,i.all⟩
  obtain ⟨vj,lj,rj⟩ := localCopy_spec (readout (I := I) (W := W)) j.items ⟨j.unique,j.all⟩
  refine ⟨?_,?_,?_,?_⟩
  · intro l h
    simp only [orderedCircuit,List.mem_append,List.mem_singleton] at h
    rcases h with ((rfl | ((a|rfl)|b)) | rfl) | ((a|rfl)|b)
    · exact vi
    · exact CNOT.embedLayers_valid _ hv _ a
    · exact vj
    · exact CNOT.embedLayers_valid _ (CNOT.reverseLayers_valid hv) _ b
    · exact vi
    · exact CNOT.embedLayers_valid _ hv _ a
    · exact vj
    · exact CNOT.embedLayers_valid _ (CNOT.reverseLayers_valid hv) _ b
  · simp only [orderedCircuit,List.flatten_append,List.length_append,List.flatten_singleton,
      CNOT.embedLayers_gateCount,CNOT.flatten_reverseLayers,List.length_reverse,li,lj]
    omega
  · simp [orderedCircuit,CNOT.reverseLayers]
    omega
  · intro v
    simp only [orderedCircuit,circuit,pass,List.flatten_append,List.flatten_singleton,
      CNOT.run_append,ri,rj]

def transposeRows (xs : List (List (CNOT (AdditionWires I J W)))) :=
  orderedCircuit j i (CNOT.embedLayers exchange.toEmbedding (CNOT.transposeLayers xs))

theorem orderedTranspose [Fintype W] {T : Bits I →ₗ[Bit] Bits J} (A : CleanAddition T W) :
    ∃ B : CleanAddition (transpose T) (Bank J I W),
      B.layers.flatten.length = 4*A.layers.flatten.length + 2*Fintype.card J + 2*Fintype.card I ∧
      B.layers.length = 4*A.layers.length + 4 ∧ B.layers = transposeRows i j A.layers := by
  have hv := CNOT.embedLayers_valid (exchange (I := I) (J := J) (W := W)).toEmbedding
    (CNOT.transposeLayers_valid A.valid)
  obtain ⟨v,g,d,h⟩ := orderedCircuit_spec j i (backwards A) hv
  refine ⟨⟨_,v,?_⟩,?_,?_,rfl⟩
  · intro x y
    rw [h,run,readTranspose]
  · simpa only [backwards,CNOT.embedLayers_gateCount,CNOT.transposeLayers_gateCount] using g
  · simpa only [backwards,CNOT.embedLayers_depth,CNOT.transposeLayers_depth] using d

end QLDPCEncoding.BorrowedReadout
