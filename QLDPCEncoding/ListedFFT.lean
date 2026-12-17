import QLDPCEncoding.ButterflyListing
import QLDPCEncoding.FieldFactorCost

namespace QLDPCEncoding.AdditiveFFT.BinaryField
open ButterflyCircuit

variable {s : ℕ} {B : Type}

abbrev Coordinates (s : ℕ) := Bits (Fin s)
noncomputable abbrev fieldList (l : List (Coordinates s)) := l.map (powerCoordinates s).symm

def paths : (l : List (Coordinates s)) → List (Path (fieldList l))
  | [] => [()]
  | _::l => [false,true] ×ˢ paths l

theorem paths_spec (l : List (Coordinates s)) :
    (paths l).Nodup ∧ ∀ p, p ∈ paths l := by
  induction l with
  | nil =>
    constructor
    · exact List.nodup_singleton _
    · intro p; change Unit at p; cases p; exact List.mem_singleton.mpr rfl
  | cons b l ih =>
    rw [paths]
    refine ⟨List.Nodup.product (by decide : [false,true].Nodup) ih.1,?_⟩
    intro p
    change Bool × Path (fieldList l) at p
    exact List.mem_product.mpr ⟨by cases p.1 <;> simp,ih.2 _⟩

def topSlot (b : Coordinates s) (l : List (Coordinates s)) :
    Wire (B × Path (fieldList l)) (Fin s) ↪ ArrayWire B (fieldList (b::l)) (Fin s) :=
  ⟨fun p => (p.1.1,(p.2.1,p.1.2),p.2.2),by
    rintro ⟨⟨a,x⟩,t,i⟩ ⟨⟨d,y⟩,v,j⟩ h
    change (a,(t,x),i) = (d,(v,y),j) at h
    simp at h; simp [h]⟩

def childSlot (b : Coordinates s) (l : List (Coordinates s)) :
    ArrayWire (B × Bool) (fieldList l) (Fin s) ↪ ArrayWire B (fieldList (b::l)) (Fin s) :=
  ⟨fun p => (p.1.1,(p.1.2,p.2.1),p.2.2),by
    rintro ⟨⟨a,t⟩,x,i⟩ ⟨⟨d,v⟩,y,j⟩ h
    change (a,(t,x),i) = (d,(v,y),j) at h
    simp at h; simp [h]⟩

variable [NeZero s]

def fftLayers (u : Word s) (hs : 0 < s) :
    (l : List (Coordinates s)) → {B : Type} → List B → (B → Coordinates s) →
      List (List (CNOT (ArrayWire B (fieldList l) (Fin s))))
  | [], _, _, _ => []
  | b::l, B, bs, a =>
    let M := fun p : B × Path (fieldList l) => multiplier u (evalFactor u hs l b (a p.1))
    let A := orderedLayers (bs ×ˢ paths l) (List.finRange s) M
    let D := fftLayers u hs l (bs ×ˢ [false,true])
      (fun p => freeze (a p.1 + if p.2 then b else 0))
    CNOT.embedLayers (topSlot b l) A ++ CNOT.embedLayers (childSlot b l) D

end QLDPCEncoding.AdditiveFFT.BinaryField
