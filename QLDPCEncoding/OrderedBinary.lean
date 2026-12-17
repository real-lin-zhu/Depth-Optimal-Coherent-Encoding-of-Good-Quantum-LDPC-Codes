import QLDPCEncoding.OrderedZeta

namespace QLDPCEncoding.RowMap
open AdditiveFFT
variable {R : Type} [Fintype R] [DecidableEq R] {p : ℕ}
    (r : Fin (Fintype.card R) ≃ R) (hp : Fintype.card R ≤ 2^p) (M : Matrix R R Bit)

set_option synthInstance.maxSize 4096

def fanOrder :=
  (WireOrder.numbered r).pairs (WireOrder.masks (Equiv.refl (Fin p)))

def binaryLayers : List (List (CNOT (AdditionWires R R (Scratch R R (Fin p) (Fin p))))) :=
  let a := (numberedCopies r p).layers
  let b := (numberedLink r r hp hp M).layers
  let c := BorrowedReadout.transposeRows (WireOrder.numbered r).toVisitOrder
    (fanOrder (p := p) r).toVisitOrder a
  CleanAddition.composeLayers a (CleanAddition.composeLayers b c)

theorem binaryLayers_spec :
    ∃ A : CleanAddition M.mulVecLin (Scratch R R (Fin p) (Fin p)),
      A.layers.length = 12*p+12 ∧
      A.layers.flatten.length ≤ 2*copyCost (Fintype.card R) p +
        2*(Fintype.card R*Fintype.card R) + 4*copyCost (Fintype.card R) p +
        2*(Fintype.card R*2^p) + 2*Fintype.card R ∧
      A.layers = binaryLayers r hp M := by
  let A := numberedCopies r p
  let B := numberedLink r r hp hp M
  obtain ⟨D,gd,dd,hD⟩ := BorrowedReadout.orderedTranspose (WireOrder.numbered r).toVisitOrder
    (fanOrder (p := p) r).toVisitOrder A
  obtain ⟨da,ga⟩ := numberedCopies_cost r p
  obtain ⟨db,gb⟩ := numberedLink_cost r r hp hp M
  rw [← factor (slot r hp) (slot r hp) M]
  refine ⟨A.compose (B.compose D),?_⟩
  obtain ⟨g,d⟩ := A.compose_resources (B.compose D)
  obtain ⟨g',d'⟩ := B.compose_resources D
  rw [g,d,g',d',dd,gd,Fintype.card_prod,Fintype.card_finset,Fintype.card_fin]
  unfold A B
  rw [da,db]
  refine ⟨by omega,by omega,?_⟩
  change CleanAddition.composeLayers _ (CleanAddition.composeLayers _ D.layers) = _
  rw [hD]
  rfl

end QLDPCEncoding.RowMap
