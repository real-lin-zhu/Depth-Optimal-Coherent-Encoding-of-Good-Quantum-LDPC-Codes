import QLDPCEncoding.NativeDiagonalObstruction
import QLDPCEncoding.PairedEndpointRank

/-!
# The inverse-label permutation of the local check matrix
-/

namespace QLDPCEncoding

open QEC.Coding

noncomputable section

variable {B C : Type} [Fintype B] [Fintype C]

/-- The same local matrix with the two columns of each pair exchanged. -/
def pairedFlipColumns (F : Matrix C (Bool × B) Bit) : Matrix C (Bool × B) Bit :=
  F.submatrix id fun p => (!p.1, p.2)

omit [Fintype B] [Fintype C] in
theorem pairedMatrixSum_flipColumns (F : Matrix C (Bool × B) Bit) :
    pairedMatrixSum (pairedFlipColumns F) = pairedMatrixSum F := by
  apply Matrix.ext
  intro c b
  exact add_comm (F c (true, b)) (F c (false, b))

variable {G : Type} [Group G]

/-- Flipping the paired columns transports the entire row space by
the actual inverse-label permutation. -/
theorem pairedFlipColumns_rowCode (L : PairedLabels (Bool × B) G)
    (hσ : ∀ p, L.inverse p = (!p.1, p.2)) (F : Matrix C (Bool × B) Bit) :
    (parityCheckRowCode (pairedFlipColumns F).mulVecLin).carrier =
      (parityCheckRowCode F.mulVecLin).carrier.map (inverseLabelEquiv L).toLinearMap := by
  have ht : transpose (pairedFlipColumns F).mulVecLin =
      (inverseLabelEquiv L).toLinearMap.comp (transpose F.mulVecLin) := by
    rw [transpose_mulVecLin, transpose_mulVecLin]
    apply LinearMap.ext
    intro x
    funext p
    change (∑ c, F c (!p.1, p.2) * x c) = ∑ c, F c (L.inverse p) * x c
    rw [hσ]
  change LinearMap.range (transpose (pairedFlipColumns F).mulVecLin) =
    (LinearMap.range (transpose F.mulVecLin)).map (inverseLabelEquiv L).toLinearMap
  rw [ht, LinearMap.range_comp]

end

end QLDPCEncoding
