import QLDPCEncoding.SmallScan
import QLDPCEncoding.ZetaBranches
import QLDPCEncoding.IndexedForest

namespace QLDPCEncoding.AdditiveFFT
open EvalTree TailEvaluation
variable {I : Type} [Fintype I] [DecidableEq I] {m k : ℕ}
    (order : Fin m ≃ I) (E : Finset (Finset I))

def fastAt (order : Fin m ≃ I) (E : Finset (Finset I))
    (xs : VisitOrder E) (he : ∀ a ∈ E, a.card ≤ k) (L B q : ℕ) : Option (AdderImage E (Finset I)) :=
  if hp : 3*L ≤ m then
    let e := splitOrder order L hp
    let u := renameActive e k
    let v := renameSet e
    (slicedIndexed (cardOrder (Equiv.refl (Fin (3*L))))
      (cardOrder (Equiv.refl (Fin (m-3*L)))) m L B k q).map fun c =>
        let f := u.sumCongr (v.sumCongr (Equiv.refl c.1.index.carrier))
        ⟨supportBank order k c.1,CleanAddition.composeLayers (CNOT.embedLayers (CleanAddition.padPlacement (supportMap E he)) (copyRows xs))
          (CNOT.embedLayers f.toEmbedding c.2)⟩
  else none

end QLDPCEncoding.AdditiveFFT

namespace QLDPCEncoding.TailProjection
open AdditiveFFT TailEvaluation DegreeCorrection
variable {I : Type} [Fintype I] [DecidableEq I] (E : Finset (Finset I)) {m k : ℕ}

def upperAt (order : Fin m ≃ I) (xs : VisitOrder E) : Bank :=
  let b := WireOrder.raw (dualOrder E xs) inferInstance
    ((WireTag.masks order).restrict (fun s => s ∈ dual E))
  ⟨⟨BorrowedReadout.Bank (dual E) (dual E) Empty⟩,
    b.append (b.append WireOrder.empty)⟩

def coordinatesAt (order : Fin m ≃ I) (xs : VisitOrder E) (p : TailPlan E k) :
    Option (EvalTree.AdderImage E (Finset I)) :=
  match p with
  | .low _ hc => if 64 ≤ Nat.clog 2 (m+2) then
      fastAt order E xs hc (Nat.clog 2 (m+2)) (intervalRounds m k) (2^m)
    else some ⟨Bank.empty,(scanSmall order E xs).value⟩
  | .high hd _ => some ⟨upperAt E order xs,(scanUpper E
      (WireOrder.numbered order).toVisitOrder xs hd).value⟩

theorem coordinatesAt_eq (order : Fin m ≃ I) (p : TailPlan E k) :
    coordinatesAt E order (supportOrder order E) p = coordinateLayers E order p := by
  cases p
  · simp only [coordinatesAt,fastAt,scanSmall_eq,EvalTree.slicedIndexed_eq]
    rfl
  · simp only [coordinatesAt,scanUpper_eq]; rfl

end QLDPCEncoding.TailProjection
