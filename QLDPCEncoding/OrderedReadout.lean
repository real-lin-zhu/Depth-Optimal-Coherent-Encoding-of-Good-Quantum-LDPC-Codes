import QLDPCEncoding.LinePlacement
import QLDPCEncoding.OrderedTranspose

namespace QLDPCEncoding.SparseReadout
open AdditiveFFT
variable {I J W P : Type}

abbrev EdgeList (I J : Type) := List (List (J × I))

def Orders (xs : EdgeList I J) (V : SparseLayers I J) :=
  List.Forall₂ (fun x (v : Matching I J) => x.Perm v.edges.toList) xs V

def loadList (p : GatePlacement I J P) (xs : EdgeList I J) :=
  xs.map (fun l => l.map p.gate)

def orderedRead (xs : EdgeList I J) (j : VisitOrder J)
    (A : List (List (CNOT (Bank J J W)))) :=
  let a := CNOT.embedLayers place A ++ [localCopy readout j.items] ++
    CNOT.embedLayers place (CNOT.reverseLayers A)
  let b := loadList (load (W := W)) xs
  b ++ a ++ b ++ a

variable [DecidableEq I] [DecidableEq J] [DecidableEq W] [DecidableEq P]
variable {xs : EdgeList I J} {V : SparseLayers I J}

theorem Orders.load_spec (h : Orders xs V) (p : GatePlacement I J P) :
    CNOT.ValidLayers (loadList p xs) ∧
    (loadList p xs).flatten.length = V.gateCount ∧
    (loadList p xs).length = V.length ∧
    ∀ v, CNOT.run (loadList p xs).flatten v = CNOT.run (p.emitLayers V).flatten v := by
  induction h with
  | nil => exact ⟨(by intro l h; cases h),rfl,rfl,fun _ => rfl⟩
  | @cons x y l r hp _ ih =>
    obtain ⟨hv,hg,hr⟩ := p.permuted_matching y hp
    obtain ⟨ha,hb,hc,hd⟩ := ih
    simp only [loadList,List.map_cons,List.flatten_cons,List.length_append,List.length_cons,
      GatePlacement.emitLayers,SparseLayers.gateCount,List.sum_cons,CNOT.run_append] at *
    refine ⟨?_,by rw [hg,hb],by rw [hc],?_⟩
    · intro z hz
      rcases List.mem_cons.mp hz with rfl|hz
      · exact hv
      · exact ha z hz
    · intro v
      rw [hr,hd]

variable [Fintype J]

theorem Orders.read_spec (h : Orders xs V) (j : VisitOrder J)
    (A : List (List (CNOT (Bank J J W)))) (hv : CNOT.ValidLayers A) :
    let z := orderedRead xs j A
    CNOT.ValidLayers z ∧
      z.flatten.length = 4*A.flatten.length + 2*V.gateCount + 2*Fintype.card J ∧
      z.length = 4*A.length + 2*V.length + 2 ∧
      ∀ v, CNOT.run z.flatten v = CNOT.run (circuit V A).flatten v := by
  obtain ⟨vi,li,di,ri⟩ := h.load_spec (load (W := W))
  obtain ⟨vj,lj,rj⟩ := localCopy_spec (readout (I := I) (W := W)) j.items ⟨j.unique,j.all⟩
  refine ⟨?_,?_,?_,?_⟩
  · intro l hl
    simp only [orderedRead,List.mem_append,List.mem_singleton] at hl
    rcases hl with ((h₁ | ((a|rfl)|b)) | h₂) | ((a|rfl)|b)
    · exact vi l h₁
    · exact CNOT.embedLayers_valid _ hv _ a
    · exact vj
    · exact CNOT.embedLayers_valid _ (CNOT.reverseLayers_valid hv) _ b
    · exact vi l h₂
    · exact CNOT.embedLayers_valid _ hv _ a
    · exact vj
    · exact CNOT.embedLayers_valid _ (CNOT.reverseLayers_valid hv) _ b
  · simp only [orderedRead,List.flatten_append,List.length_append,List.flatten_singleton,
      CNOT.embedLayers_gateCount,CNOT.flatten_reverseLayers,List.length_reverse,li,lj]
    omega
  · simp [orderedRead,CNOT.reverseLayers,di]
    omega
  · intro v
    simp only [orderedRead,circuit,pass,List.flatten_append,List.flatten_singleton,
      CNOT.run_append,ri,rj]
    rfl

end QLDPCEncoding.SparseReadout
