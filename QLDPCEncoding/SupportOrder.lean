import QLDPCEncoding.BatchedEvaluation

namespace QLDPCEncoding.AdditiveFFT
open EvalTree

variable {I : Type} [DecidableEq I] {m k : ℕ}

def supportOrder (order : Fin m ≃ I) (E : Finset (Finset I)) : VisitOrder E :=
  let p := fun s => order.finsetCongr s ∈ E
  let e : {s // p s} ≃ E := order.finsetCongr.subtypeEquiv (fun _ => Iff.rfl)
  let h := TailEvaluation.selected p
  ⟨_,h.1.map e.injective,fun x =>
    List.mem_map.mpr ⟨e.symm x,h.2 _,e.apply_symm_apply _⟩⟩

def supportMap (E : Finset (Finset I)) (he : ∀ a ∈ E, a.card ≤ k) : E ↪ Active I k :=
  ⟨fun a => ⟨a.val,he _ a.property⟩,by intro a b h; exact Subtype.ext (congrArg (fun x : Active I k => x.val) h)⟩

def supportRows (order : Fin m ≃ I) (E : Finset (Finset I)) (he : ∀ a ∈ E, a.card ≤ k) :=
  CNOT.embedLayers (CleanAddition.padPlacement (supportMap E he))
    (copyRows (supportOrder order E))

def splitOrder (order : Fin m ≃ I) (L : ℕ) (hp : 3*L ≤ m) :
    Fin (3*L) ⊕ Fin (m-3*L) ≃ I :=
  finSumFinEquiv.trans ((finCongr (Nat.add_sub_of_le hp)).trans order)

variable [Fintype I]

def supportBank (order : Fin m ≃ I) (k : ℕ) (W : Bank) : Bank :=
  ⟨⟨Active I k ⊕ Empty ⊕ W.index.carrier⟩,
    (WireOrder.active order k).append (WireOrder.empty.append W.order)⟩

def fastLayers (order : Fin m ≃ I) (E : Finset (Finset I))
    (he : ∀ a ∈ E, a.card ≤ k) (L B q : ℕ) : Option (AdderImage E (Finset I)) :=
  if hp : 3*L ≤ m then
    let e := splitOrder order L hp
    let u := renameActive e k
    let v := renameSet e
    (slicedLayers (cardOrder (Equiv.refl (Fin (3*L))))
      (cardOrder (Equiv.refl (Fin (m-3*L)))) m L B k q).map fun c =>
        let f := u.sumCongr (v.sumCongr (Equiv.refl c.1.index.carrier))
        ⟨supportBank order k c.1,CleanAddition.composeLayers (supportRows order E he)
          (CNOT.embedLayers f.toEmbedding c.2)⟩
  else none

end QLDPCEncoding.AdditiveFFT
