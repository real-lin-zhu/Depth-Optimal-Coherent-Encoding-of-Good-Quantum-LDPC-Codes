import QLDPCEncoding.BankRouting

namespace QLDPCEncoding.SparseReadout
open AdditiveFFT BitListing
variable {I J B W P : Type} {i j k d n : ℕ}
    (lines : Fin d ≃ B) (left : Fin i ≃ I) (right : Fin j ≃ J)
    (o : WireOrder W)

def tags : WireOrder (Wire I J W) :=
  let a := WireOrder.numbered left
  let b := WireOrder.numbered right
  a.append (b.append (b.append (b.append o)))

def offsets (e : W ≃ Fin k) : Wire I J W ≃ Wire I J (Fin k) :=
  (Equiv.refl I).sumCongr ((Equiv.refl J).sumCongr
    ((Equiv.refl J).sumCongr ((Equiv.refl J).sumCongr e)))

def indexed (h : o.items.length = k) :
    WireOrder.Routing o (o.position.trans (finCongr h)) := by
  subst k
  exact o.offsetRouting

variable [Fintype W]
def routed : WireOrder.Routing (tags left right o) (offsets (o.position.trans (finCongr o.length))) :=
  let a := (WireOrder.numbered left).identityRouting
  let b := (WireOrder.numbered right).identityRouting
  a.append (b.append (b.append (b.append (indexed o o.length))))

theorem placement_eq (fit : 2*j+k ≤ (d-1)*(i+j)) (e : B × (I ⊕ J) ≃ P)
    (b : B) (dest : P ≃ Fin n) (a : W ≃ Fin k) :
    (offsets a).toEmbedding.trans
      (numberedPlacement lines left right (Equiv.refl _) fit e b dest) =
    numberedPlacement lines left right a.symm fit e b dest := by
  ext x
  rcases x with x|x|x|x|x <;> rfl

variable (fit : 2*j+Fintype.card W ≤ (d-1)*(i+j)) (e : B × (I ⊕ J) ≃ P)
    (b : B) (dest : P ≃ Fin n) (w : ℕ) (L : List (List (CNOT (Wire I J W))))

def routedLine :=
  (routed left right o).routeLayers
    (numberedPlacement lines left right (Equiv.refl _) fit e b dest) w L

theorem routedLine_spec (hn : 0 < n) :
    let z := routedLine lines left right o fit e b dest w L
    let a := numberedPlacement lines left right (o.position.trans (finCongr o.length)).symm fit e b dest
    let t := tags left right o
    z.value = some ((CNOT.embedLayers a L).map (List.map BitListing.pairs)) ∧
    z.work ≤ t.directoryWork w + resolveBudget w L.flatten.length L.length t.size := by
  have h := (routed left right o).routeLayers_spec
    (numberedPlacement lines left right (Equiv.refl _) fit e b dest) hn w L
  rw [placement_eq] at h
  exact h

end QLDPCEncoding.SparseReadout
