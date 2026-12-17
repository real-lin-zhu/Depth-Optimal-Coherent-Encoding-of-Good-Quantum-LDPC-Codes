import QLDPCEncoding.RankMatrix

namespace QLDPCEncoding.TailProjection
open Finset TailEvaluation AdditiveFFT
variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  (E : Finset (Finset I)) (h : ClosedBelow E)
  (v : Fin (Fintype.card I) ≃ I) (o : VisitOrder E)
  (j : Fin (Fintype.card J) ≃ J) (x : J → J → Bits (Finset I))

def channels (J I : Type) [Fintype J] [Fintype I] := Fintype.card J*(Fintype.card I+1)

theorem channelCard (J I : Type) [Fintype J] [Fintype I] :
    Fintype.card (J × Rank I) = channels J I := by simp [Rank,channels]

def dualOrder : VisitOrder (dual E) :=
  ⟨o.items.map (flip E).symm,o.unique.map (flip E).symm.injective,fun a =>
    List.mem_map.mpr ⟨flip E a,o.all _,(flip E).symm_apply_apply _⟩⟩

def channelOrder (I : Type) [Fintype I] :=
  cardOrder (finProdFinEquiv.symm.trans (j.prodCongr (Equiv.refl (Rank I))))

def pairOrder :=
  ((WireOrder.numbered j).pairs (WireOrder.labels o)).toVisitOrder

def readTable (u : Bits (Finset I)) (s : Finset I) : Bit :=
  CNOT.run (prefixLayers v).flatten (fun t => u tᶜ) sᶜ

theorem readTable_eq (u : Bits (Finset I)) (s : Finset I) :
    readTable v u s = upper univ u s := by
  rw [readTable,prefixRun,upper,← sum_filter]
  apply sum_bij (fun t _ => tᶜ)
  · intro t ht
    simp only [mem_filter,mem_univ,true_and]
    exact le_compl_comm.mp (mem_powerset.mp ht)
  · intro a _ b _ h
    exact compl_injective h
  · intro a ha
    refine ⟨aᶜ,mem_powerset.mpr ?_,compl_compl _⟩
    exact compl_le_compl_iff_le.mpr (mem_filter.mp ha).2
  · intro _ _; rfl

set_option synthInstance.maxSize 8192
set_option maxHeartbeats 1200000

variable {p : ℕ} (hp : channels J I ≤ 2^p)

def productRows :=
  sandwichLayers E h (WireOrder.numbered v).toVisitOrder o (pairOrder E o j)
    (channelOrder j I) (rankMatrix E v x) (slot E J) ((channelCard J I).le.trans hp)

theorem productRows_spec :
    ∃ A : CleanAddition (convolution E h x) (RankWork E (J × Rank I) p),
      A.layers.length = 8*Fintype.card I+24*p+31 ∧
      A.layers.flatten.length ≤ rankGates (Fintype.card I) (Fintype.card J)
        (channels J I) p * E.card ∧
      Fintype.card (RankWork E (J × Rank I) p) = rankSpace (channels J I) p * E.card ∧
      A.layers = productRows E h v o j x hp := by
  obtain ⟨A,d,g,w,a⟩ := sandwichCircuit E h (mix E x) (WireOrder.numbered v).toVisitOrder
    o (pairOrder E o j) (channelOrder j I) (rankMatrix E v x)
    (rankMatrix_spec E v x) (slot E J) p ((channelCard J I).le.trans hp)
  rw [channelCard] at g w
  exact ⟨A,d,g,w,a⟩

abbrev HighWork (J : Type) (p : ℕ) :=
  BorrowedReadout.Bank (J × dual E) (J × dual E) (RankWork (dual E) (J × Rank I) p)

def highRows (hd : ClosedBelow (dual E)) :=
  let u := (Equiv.refl J).prodCongr (flip E)
  let d := dualOrder E o
  let a := productRows (dual E) hd v d j (fun i j => x j i) hp
  let b := pairOrder (dual E) d j
  CNOT.embedLayers (u.sumCongr (u.sumCongr (Equiv.refl (HighWork E J p)))).toEmbedding
    (BorrowedReadout.transposeRows b b a)

end QLDPCEncoding.TailProjection
