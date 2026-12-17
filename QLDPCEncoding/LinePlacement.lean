import QLDPCEncoding.SparseReadout
import QLDPCEncoding.DegreeOrder
import QLDPCEncoding.GateLookup

namespace QLDPCEncoding.SparseReadout
open AdditiveFFT BitListing
variable {I J B W P : Type} {i j d k n : ℕ}

def address (e : B × (I ⊕ J) ≃ P) (b : B)
    (f : Bank J J W ↪ {a : B // a ≠ b} × (I ⊕ J)) : Wire I J W ↪ P where
  toFun := Sum.elim (fun i => e (b,.inl i))
    (Sum.elim (fun j => e (b,.inr j)) (fun w => e ((f w).1.val,(f w).2)))
  inj' := by
    rintro (i|j|w) (i'|j'|w') h <;> simp only [Sum.elim_inl,Sum.elim_inr,
      Equiv.apply_eq_iff_eq,Prod.mk.injEq,Sum.inl.injEq,Sum.inr.injEq] at h
    · rw [h.2]
    · cases h.2
    · exact ((f w').1.property h.1.symm).elim
    · cases h.2
    · rw [h.2]
    · exact ((f w').1.property h.1.symm).elim
    · exact ((f w).1.property h.1).elim
    · exact ((f w).1.property h.1).elim
    · rw [f.injective (Prod.ext (Subtype.ext h.1) h.2)]

variable (lines : Fin d ≃ B) (left : Fin i ≃ I) (right : Fin j ≃ J) (work : Fin k ≃ W)

def bankOrder : Fin (j+(j+k)) ≃ Bank J J W :=
  finSumFinEquiv.symm.trans (right.sumCongr (finSumFinEquiv.symm.trans (right.sumCongr work)))

def wireOrder : Fin (i+(j+(j+(j+k)))) ≃ Wire I J W :=
  finSumFinEquiv.symm.trans
    (left.sumCongr (finSumFinEquiv.symm.trans (right.sumCongr (bankOrder right work))))



/-- Borrow the first available positions after skipping the occupied line.
The two passes of the circuit receive the same embedding. -/
def borrow (fit : 2*j+k ≤ (d-1)*(i+j)) (b : B) : Bank J J W ↪ {a : B // a ≠ b} × (I ⊕ J) :=
  (bankOrder right work).symm.toEmbedding.trans
    ((Fin.castLEEmb (show j+(j+k) ≤ (d-1)*(i+j) by omega)).trans
      (finProdFinEquiv.symm.trans ((withoutIndex lines b).prodCongr
        (finSumFinEquiv.symm.trans (left.sumCongr right)))).toEmbedding)

def linePlace (fit : 2*j+k ≤ (d-1)*(i+j)) (e : B × (I ⊕ J) ≃ P) (b : B) :=
  address e b (borrow lines left right work fit b)

def numberedPlacement (fit : 2*j+k ≤ (d-1)*(i+j)) (e : B × (I ⊕ J) ≃ P) (b : B) (dest : P ≃ Fin n) :=
  (linePlace lines left right work fit e b).trans dest.toEmbedding

theorem translated (fit : 2*j+k ≤ (d-1)*(i+j)) (e : B × (I ⊕ J) ≃ P) (b : B) (dest : P ≃ Fin n)
    (hn : 0 < n) (w : ℕ) (L : List (List (CNOT (Wire I J W)))) :
    let o := wireOrder left right work
    let f := numberedPlacement lines left right work fit e b dest
    let z := addressGates w o (wiring o f) L
    z.value = some ((CNOT.embedLayers f L).flatten.map pairs) ∧
    z.work ≤ 2*fetchBudget w (L.flatten.length+(i+(j+(j+(j+k))))) +
      L.flatten.length*(6*w+6) :=
  addressGates_spec hn w _ _ _ (List.Perm.refl _) _

end QLDPCEncoding.SparseReadout
