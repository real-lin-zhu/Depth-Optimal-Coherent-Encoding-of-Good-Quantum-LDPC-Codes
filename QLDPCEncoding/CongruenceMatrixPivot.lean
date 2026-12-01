import QLDPCEncoding.CongruenceCommonMultiples
import Mathlib.Data.Matrix.Block

/-!
# Clearing a matrix pivot over the completed algebra

Left common multiples clear the pivot column and right common multiples
clear the pivot row. Each change is a product of a diagonal scaling
with nonzero entries and an invertible shear. The pivot itself stays
fixed throughout the reduction.
-/

namespace QLDPCEncoding.CongruenceSeed

namespace MatrixPivot

variable {R ι κ : Type*} [Ring R] [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

/-- The first slot of a split matrix carries a single pivot. -/
def singleton (a : R) : Matrix Unit Unit R := fun _ _ => a

/-- Subtract multiples of the first row from the other rows. -/
def lowerShear (v : Matrix ι Unit R) : Matrix (Unit ⊕ ι) (Unit ⊕ ι) R :=
  Matrix.fromBlocks 1 0 (-v) 1

/-- Subtract multiples of the first column from the other columns. -/
def upperShear (z : Matrix Unit κ R) : Matrix (Unit ⊕ κ) (Unit ⊕ κ) R :=
  Matrix.fromBlocks 1 (-z) 0 1

theorem lowerShear_mul_neg (v : Matrix ι Unit R) : lowerShear v * lowerShear (-v) = 1 := by
  simp [lowerShear, Matrix.fromBlocks_multiply, Matrix.fromBlocks_one]

theorem upperShear_mul_neg (z : Matrix Unit κ R) : upperShear z * upperShear (-z) = 1 := by
  simp [upperShear, Matrix.fromBlocks_multiply, Matrix.fromBlocks_one]

/-- The diagonal scaling fixes the first coordinate. -/
def scale (u : ι → R) : Matrix (Unit ⊕ ι) (Unit ⊕ ι) R :=
  Matrix.diagonal (Sum.elim (fun _ => 1) u)

private theorem lowerShear_mul_scale (u : ι → R) (v : Matrix ι Unit R) :
    lowerShear v * scale u = Matrix.fromBlocks 1 0 (-v) (Matrix.diagonal u) := by
  rw [scale, ← Matrix.fromBlocks_diagonal]
  simp [lowerShear, Matrix.fromBlocks_multiply, Matrix.diagonal_one]

private theorem scale_mul_upperShear (w : κ → R) (z : Matrix Unit κ R) :
    scale w * upperShear z = Matrix.fromBlocks 1 (-z) 0 (Matrix.diagonal w) := by
  rw [scale, ← Matrix.fromBlocks_diagonal]
  simp [upperShear, Matrix.fromBlocks_multiply, Matrix.diagonal_one]

/-- Split off the first entry after clearing its column and row.
Both scaling vectors have nonzero entries. -/
theorem exists_clear [Nontrivial R]
    (leftCommon : ∀ {x y : R}, x ≠ 0 → y ≠ 0 → ∃ u v, u ≠ 0 ∧ v ≠ 0 ∧ u * x = v * y)
    (rightCommon : ∀ {x y : R}, x ≠ 0 → y ≠ 0 → ∃ u v, u ≠ 0 ∧ v ≠ 0 ∧ x * u = y * v)
    {a : R} (ha : a ≠ 0) (b : Matrix Unit κ R) (c : Matrix ι Unit R) (d : Matrix ι κ R) :
    ∃ (u : ι → R) (w : κ → R) (v : Matrix ι Unit R) (z : Matrix Unit κ R) (core : Matrix ι κ R),
      (∀ i, u i ≠ 0) ∧ (∀ j, w j ≠ 0) ∧
      (lowerShear v * scale u) * Matrix.fromBlocks (singleton a) b c d * (scale w * upperShear z) =
        Matrix.fromBlocks (singleton a) 0 0 core := by
  classical
  have hleft (i : ι) : ∃ u v : R, u ≠ 0 ∧ u * c i () = v * a := by
    by_cases h : c i () = 0
    · exact ⟨1, 0, one_ne_zero, by rw [h, mul_zero, zero_mul]⟩
    · obtain ⟨u, v, hu, _, huv⟩ := leftCommon h ha
      exact ⟨u, v, hu, huv⟩
  have hright (j : κ) : ∃ w z : R, w ≠ 0 ∧ b () j * w = a * z := by
    by_cases h : b () j = 0
    · exact ⟨1, 0, one_ne_zero, by rw [h, zero_mul, mul_zero]⟩
    · obtain ⟨w, z, hw, _, hwz⟩ := rightCommon h ha
      exact ⟨w, z, hw, hwz⟩
  choose u v hu huv using hleft
  choose w z hw hwz using hright
  let v' : Matrix ι Unit R := fun i _ => v i
  let z' : Matrix Unit κ R := fun _ j => z j
  have hcol : Matrix.diagonal u * c = v' * singleton a := by
    apply Matrix.ext
    intro i j
    cases j
    rw [Matrix.diagonal_mul, Matrix.mul_apply]
    simpa only [Fintype.sum_unique, v', singleton] using huv i
  have hrow : b * Matrix.diagonal w = singleton a * z' := by
    apply Matrix.ext
    intro i j
    cases i
    rw [Matrix.mul_diagonal, Matrix.mul_apply]
    simpa only [Fintype.sum_unique, z', singleton] using hwz j
  let lowerBlock := Matrix.diagonal u * d - v' * b
  refine ⟨u, w, v', z', lowerBlock * Matrix.diagonal w, hu, hw, ?_⟩
  rw [lowerShear_mul_scale, scale_mul_upperShear, Matrix.fromBlocks_multiply]
  simp only [Matrix.one_mul, Matrix.zero_mul, add_zero, Matrix.neg_mul, hcol, neg_add_cancel]
  have hblock : -(v' * b) + Matrix.diagonal u * d = lowerBlock := neg_add_eq_sub _ _
  rw [hblock, Matrix.fromBlocks_multiply]
  simp only [Matrix.mul_one, Matrix.zero_mul, Matrix.mul_zero, add_zero, Matrix.mul_neg,
    hrow, neg_add_cancel, neg_zero, zero_add]

theorem exists_clear_completion {N : ℕ} {a : LevelFourCompletion N} (ha : a ≠ 0)
    (b : Matrix Unit κ (LevelFourCompletion N)) (c : Matrix ι Unit (LevelFourCompletion N))
    (d : Matrix ι κ (LevelFourCompletion N)) :
    ∃ (u : ι → LevelFourCompletion N) (w : κ → LevelFourCompletion N)
      (v : Matrix ι Unit (LevelFourCompletion N)) (z : Matrix Unit κ (LevelFourCompletion N))
      (core : Matrix ι κ (LevelFourCompletion N)),
      (∀ i, u i ≠ 0) ∧ (∀ j, w j ≠ 0) ∧
      (lowerShear v * scale u) * Matrix.fromBlocks (singleton a) b c d * (scale w * upperShear z) =
        Matrix.fromBlocks (singleton a) 0 0 core :=
  exists_clear (@completedLevelFour_exists_left_common_multiple N)
    (@completedLevelFour_exists_right_common_multiple N) ha b c d

end MatrixPivot

end QLDPCEncoding.CongruenceSeed
