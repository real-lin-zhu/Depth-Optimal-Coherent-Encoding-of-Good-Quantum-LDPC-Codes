import QLDPCEncoding.CircuitColumns
import QLDPCEncoding.SlotOrder
import QLDPCEncoding.SuffixListing

namespace QLDPCEncoding.AdditiveFFT
variable {K B I U R : Type} {l : List K} {n a b r : ℕ}

def inputWire (p : Slot B l r I) : ArrayWire B l I := (p.1,p.2.1.val,p.2.2)

def outputWire (row : R ↪ U × B × I) (point : U ↪ Path l) (i : R) :
    ArrayWire B l I := ((row i).2.1,point (row i).1,(row i).2.2)

variable (order : Fin n ≃ ArrayWire B l I) (rows : Fin b ≃ R)
    (cols : Fin a ≃ Slot B l r I) (row : R ↪ U × B × I) (point : U ↪ Path l)
    (L : List (List (CNOT (ArrayWire B l I))))

def interpolationMatrix :=
  CNOT.circuitColumns order (inputWire ∘ cols) (outputWire row point ∘ rows) L.flatten

theorem interpolationMatrix_work :
    (interpolationMatrix order rows cols row point L).work ≤
      a*(2*n+1+(L.flatten.length*(4*n+2)+2*b)) :=
  CNOT.circuitColumns_work _ _ _ _

variable [DecidableEq B] [DecidableEq I]

theorem fill_single (j : Fin a) :
    fill l r (fun t => (Pi.single j 1 : Bits (Fin a)) (cols.symm t)) =
      Pi.single (inputWire (cols j)) 1 := by
  funext p
  rcases p with ⟨d,t,i⟩
  change (if h : rank l t < r then (Pi.single j 1 : Bits (Fin a)) (cols.symm (d,⟨t,h⟩,i))
    else 0) = _
  rw [Pi.single_apply]
  split
  · rename_i h
    have he : cols.symm (d,⟨t,h⟩,i) = j ↔ (d,t,i) = inputWire (cols j) := by
      rw [Equiv.symm_apply_eq]
      generalize cols j = q
      rcases q with ⟨d',⟨t',h'⟩,i'⟩
      simp [inputWire,Subtype.ext_iff]
    simp only [Pi.single_apply,he]
  · rename_i h
    rw [if_neg]
    intro he
    exact h (show rank l t < r by
      have ht := congrArg (fun x : ArrayWire B l I => x.2.1) he
      change t = (cols j).2.1.val at ht
      rw [ht]
      exact (cols j).2.1.property)

theorem interpolationMatrix_eq [DecidableEq R] :
    (interpolationMatrix order rows cols row point L).value =
      Suffix.orderedMatrix rows cols (rowMap row l point L r) := by
  ext i j
  rw [interpolationMatrix,CNOT.circuitColumns_value]
  simp only [Suffix.orderedMatrix,LinearMap.toMatrix'_apply,LinearMap.comp_apply,
    rowMap,CNOT.linearRun_apply]
  change _ = sample row l point (CNOT.run L.flatten
    (fill l r (fun t => (Pi.single j 1 : Bits (Fin a)) (cols.symm t)))) (rows i)
  rw [fill_single]
  rfl

/-- Keep the concrete column order and measured computation together. -/
structure LocalMatrix (R T : Type) [Fintype R] [Fintype T] where
  cols : Fin (Fintype.card T) ≃ T
  table : Counted (Matrix (Fin (Fintype.card R)) (Fin (Fintype.card T)) Bit)

def matrixSweep (a n d v : ℕ) := a*(2*n+1+(d*n*(4*n+2)+2*v))

def cardOrder {X : Type} [Fintype X] {k : ℕ} (e : Fin k ≃ X) :
    Fin (Fintype.card X) ≃ X :=
  (finCongr (by simpa using Fintype.card_congr e.symm)).trans e

end QLDPCEncoding.AdditiveFFT
