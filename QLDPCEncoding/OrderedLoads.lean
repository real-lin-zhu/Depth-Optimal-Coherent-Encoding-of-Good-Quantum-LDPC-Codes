import QLDPCEncoding.PivotPattern
import QLDPCEncoding.PlacedLines
import QLDPCEncoding.OrderedTranslationGates

namespace QLDPCEncoding
open OrderedTranslationTerms OrderedTranslationGates FastLine SparseReadout

namespace PivotPattern
variable {A I G : Type} [Fintype A] [DecidableEq A] [Fintype I] [DecidableEq I]
  {H : Matrix I A Bit} {flip : A → A} (D : PivotPattern flip H)

def inputs : Finset A := Finset.univ \ Finset.univ.map D.second

structure Split where
  order : Fin (Fintype.card D.inputs) ≃ D.inputs
  layout : (↥D.inputs ⊕ I) ≃ A
  first : ∀ i, layout (.inl i) = i.val
  second : ∀ j, layout (.inr j) = D.second j

variable [Group G] [Fintype G] [DecidableEq G] (L : PairedLabels A G)
    (hf : L.inverse = flip) (hG : IsPGroup 2 G)

include L hf hG in
theorem hasSplit : Nonempty D.Split := by
  let P := D.atGroup L hf hG
  exact ⟨⟨(Fintype.equivFin _).symm,P.splitLabels,fun _ => rfl,fun _ => rfl⟩⟩

variable (s : D.Split) {r a n : ℕ} (rows : Fin r ≃ I)
    (labels : Fin a ≃ A) (go : Fin n ≃ G) (gen : A → G)

def wires (X : Type) : (↥D.inputs × X) ⊕ (I × X) ≃ A × X :=
  (Equiv.sumProdDistrib _ _ _).symm.trans (s.layout.prodCongr (Equiv.refl X))

theorem wires_eq : D.wires s G = (D.atGroup L hf hG).splitWires := by
  apply Equiv.ext
  rintro (⟨i,g⟩|⟨j,g⟩)
  · exact Prod.ext (s.first i) rfl
  · exact Prod.ext (s.second j) rfl

def loads :=
  shiftedTerms rows s.order labels gen flip 1 H (D.localChange.val.submatrix id Subtype.val)

theorem loads_perm (hg : ∀ i, gen i = L.generator i) :
    (D.loads s rows labels gen).Perm (translationTerms (D.atGroup L hf hG).loadBlock) := by
  subst flip
  have hp := decoded_shiftedTerms_perm L (Equiv.refl G) rows s.order labels gen hg
    1 H (D.localChange.val.submatrix id Subtype.val)
  rw [show decodeTerm (I := ↥D.inputs) (J := I) (Equiv.refl G) = id from rfl,List.map_id,
    ← RingHom.mapMatrix_apply,map_one,Matrix.one_mul] at hp
  exact hp

def loadRows (right : Bool) :=
  (D.loads s rows labels gen).map (edges go (· * ·) Inv.inv right)

theorem loadRows_spec (right : Bool) :
    Orders (D.loadRows s rows labels go gen right)
      ((D.loads s rows labels gen).map (matching right)) := by
  unfold loadRows
  generalize D.loads s rows labels gen = ts
  induction ts with
  | nil => exact .nil
  | cons t ts ih =>
    have hp := decoded_edges_perm go (· * ·) Inv.inv right (Equiv.refl G)
      (fun _ _ => rfl) (fun _ => rfl) t
    rw [show decodeEdge (I := ↥D.inputs) (J := I) (Equiv.refl G) = id from rfl,List.map_id] at hp
    exact .cons hp ih

end PivotPattern
end QLDPCEncoding
