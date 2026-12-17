import QLDPCEncoding.OrderedFamily
import Mathlib.Combinatorics.Colex
import Mathlib.Logic.Equiv.Fin.Basic

namespace QLDPCEncoding.AdditiveFFT

/-- A possibly sparse integer label. Bounds multiply for tuples and add for sums. -/
structure WireTag (X : Type) where
  bound : ℕ
  encode : X ↪ Fin bound

namespace WireTag
variable {X Y K : Type} {n : ℕ}

def numbered (e : Fin n ≃ X) : WireTag X := ⟨n,e.symm.toEmbedding⟩

def empty : WireTag Empty := ⟨0,⟨Empty.elim,by intro x; cases x⟩⟩

def pairs (x : WireTag X) (y : WireTag Y) : WireTag (X × Y) :=
  ⟨_,(x.encode.prodMap y.encode).trans finProdFinEquiv.toEmbedding⟩

def append (x : WireTag X) (y : WireTag Y) : WireTag (X ⊕ Y) :=
  ⟨_,(x.encode.sumMap y.encode).trans finSumFinEquiv.toEmbedding⟩

theorem leMax {xs : List ℕ} {n : ℕ} (h : n ∈ xs) : n ≤ xs.foldr max 0 := by
  induction xs with
  | nil => contradiction
  | cons x xs ih =>
    rw [List.foldr_cons]
    rcases List.mem_cons.mp h with rfl | h
    · exact le_max_left _ _
    · exact (ih h).trans (le_max_right _ _)

def family {T : K → Type} (k : WireTag K) (o : VisitOrder K)
    (f : ∀ i, WireTag (T i)) : WireTag (Σ i, T i) :=
  let b := (o.items.map fun i => (f i).bound).foldr max 0
  have h (i : K) : (f i).bound ≤ b :=
    leMax (List.mem_map.mpr ⟨i,o.all _,rfl⟩)
  let e : (Σ i, T i) ↪ Fin k.bound × Fin b :=
    ⟨fun p => (k.encode p.1,Fin.castLE (h p.1) ((f p.1).encode p.2)),by
      rintro ⟨i,x⟩ ⟨j,y⟩ he
      obtain rfl : i = j := k.encode.injective (congrArg Prod.fst he)
      exact congrArg (Sigma.mk i) ((f i).encode.injective
        (Fin.ext (congrArg (fun z => z.2.val) he)))⟩
  ⟨_,e.trans finProdFinEquiv.toEmbedding⟩

def masks (e : Fin n ≃ X) : WireTag (Finset X) :=
  let f : X ↪ ℕ := e.symm.toEmbedding.trans ⟨Fin.val,Fin.val_injective⟩
  ⟨2^n,⟨fun s => ⟨∑ i ∈ s.map f, 2^i, Nat.geomSum_lt (m := 2) (by decide) (by
    intro i hi
    obtain ⟨x,_,rfl⟩ := Finset.mem_map.mp hi
    exact (e.symm x).isLt)⟩,by
      intro s t h
      exact Finset.map_injective f (Finset.geomSum_injective (n := 2) (le_refl _)
        (congrArg Fin.val h))⟩⟩

def restrict (x : WireTag X) (p : X → Prop) : WireTag {i // p i} :=
  ⟨x.bound,(Function.Embedding.subtype p).trans x.encode⟩

end WireTag
end QLDPCEncoding.AdditiveFFT
