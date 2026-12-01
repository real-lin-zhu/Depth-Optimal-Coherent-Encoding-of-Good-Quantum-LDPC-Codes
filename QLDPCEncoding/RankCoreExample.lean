import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Algebra.Field.ZMod
import QLDPCEncoding.Algebra

/-!
# A rank core can lose nilpotence
-/

namespace QLDPCEncoding.RankCoreExample

open Matrix
open scoped Matrix

def residual : Matrix (Fin 3) (Fin 3) Bit := !![0, 0, 0; 0, 0, 1; 1, 0, 0]

def rows : Fin 2 ↪ Fin 3 := ⟨![1, 2], by decide⟩

def columns : Fin 2 ↪ Fin 3 := ⟨![0, 2], by decide⟩

def core : Matrix (Fin 2) (Fin 2) Bit :=
  residual.submatrix rows columns + residual.submatrix rows id * residual.submatrix id columns

private theorem minor_unit : IsUnit (residual.submatrix rows columns) := by
  apply (Matrix.isUnit_iff_isUnit_det _).mpr
  apply isUnit_iff_ne_zero.mpr
  decide

/-- The manuscript's nilpotent example has a rank-two minor whose
new residual is invertible. -/
theorem loses_nilpotence :
    residual ^ 3 = 0 ∧ residual.rank = 2 ∧ IsUnit (residual.submatrix rows columns) ∧
      core = !![1, 1; 1, 0] ∧ IsUnit (core + 1) := by
  refine ⟨by decide, ?_, minor_unit, by decide, ?_⟩
  · have hLower : 2 ≤ residual.rank := by
      calc
        2 = (residual.submatrix rows columns).rank := by
          simpa only [Fintype.card_fin] using (Matrix.rank_of_isUnit _ minor_unit).symm
        _ ≤ _ := Matrix.rank_submatrix_le _ _ _
    let s : Finset (Fin 3) := {1, 2}
    have hRow : ∀ i ∉ s, residual.row i = 0 := by decide
    have hSupport : Function.support residual.row ⊆ s := fun i hi =>
      by_contra (fun h => hi (hRow i h))
    have hUpper : residual.rank ≤ 2 :=
      (Matrix.rank_le_card_of_support_subset residual s hSupport).trans_eq (by decide)
    exact le_antisymm hUpper hLower
  · apply (Matrix.isUnit_iff_isUnit_det _).mpr
    apply isUnit_iff_ne_zero.mpr
    decide

end QLDPCEncoding.RankCoreExample
