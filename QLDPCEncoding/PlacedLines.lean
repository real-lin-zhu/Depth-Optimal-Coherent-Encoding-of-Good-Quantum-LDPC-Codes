import QLDPCEncoding.LineSchedule
import QLDPCEncoding.CorrectionRows

namespace QLDPCEncoding.SparseReadout
open TailProjection FastLine
variable {I J B P : Type} [DecidableEq I] [DecidableEq J] [DecidableEq B] [DecidableEq P]
  [Fintype B] [Fintype I] [Fintype J] (lines : Fin (Fintype.card B) ≃ B)
  (left : Fin (Fintype.card I) ≃ I) (right : Fin (Fintype.card J) ≃ J)
  (e : B × (I ⊕ J) ≃ P) (xs : EdgeList I J) (a : TailImage J)

/-- Execute one family of line updates with an occupied workspace.
The available space is checked against the generated bank. -/
def placeLines : Option (List (List (CNOT P))) :=
  if h : 2*Fintype.card J + Fintype.card a.1.carrier ≤
      (Fintype.card B-1)*(Fintype.card I+Fintype.card J) then
    some (scheduleLayers lines left right a.1.address.symm e h
      (orderedRead xs (AdditiveFFT.WireOrder.numbered right).toVisitOrder a.2))
  else none

theorem placeLines_spec (V : SparseLayers I J) (hv : Orders xs V)
    (M : Bits J ≃ₗ[Bit] Bits J) (u : Cost) (ha : Issued a M.symm.toLinearMap u)
    (fit : 2*Fintype.card J + u.work ≤
      (Fintype.card B-1)*(Fintype.card I+Fintype.card J))
    (T : Module.End Bit (Bits P))
    (spec : ∀ x b i, T x (e (b,i)) = updatedLine V.linear M (fun v => x (e (b,v))) i) :
    ∃ L, placeLines lines left right e xs a = some L ∧
      CNOT.ValidLayers L ∧ CNOT.linearRun L.flatten = T ∧
      L.flatten.length ≤ Fintype.card B * (4*u.gates + 2*V.gateCount + 2*Fintype.card J) ∧
      L.length ≤ Fintype.card B * (4*u.depth + 2*V.length + 2) := by
  obtain ⟨D,hD,hg,hd,hw⟩ := ha
  have h := (Nat.add_le_add_left hw _).trans fit
  let j := (AdditiveFFT.WireOrder.numbered right).toVisitOrder
  have hvalid : CNOT.ValidLayers a.2 := hD.symm ▸ D.valid
  obtain ⟨v,g,d,r⟩ := hv.read_spec j a.2 hvalid
  have hrun (x : Bits I) (y : Bits J) (w : Bits (Bank J J a.1.carrier)) :
      CNOT.run (orderedRead xs j a.2).flatten (additionWord x y w) =
        additionWord x (y + M.symm (V.linear x)) w := by
    rw [r,hD]
    exact fromClean V D x y w
  obtain ⟨v',r',g',d'⟩ := scheduleLayers_spec lines left right a.1.address.symm e h
    _ v V.linear M hrun T spec
  rw [placeLines,dif_pos h]
  refine ⟨_,rfl,v',r',?_,?_⟩
  · rw [g',g,hD]
    gcongr
  · rw [d',d,hD]
    gcongr

end QLDPCEncoding.SparseReadout
