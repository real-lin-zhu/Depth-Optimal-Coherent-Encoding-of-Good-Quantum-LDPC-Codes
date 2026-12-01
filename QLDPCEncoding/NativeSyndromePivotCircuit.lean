import QLDPCEncoding.SystematicLine

/-!
# Identity-load inverse circuits for shifted syndrome pivots

The native pivot normalization keeps the possible round shifts in the
generator list. Its load matrix for a prescribed syndrome is local.
-/

namespace QLDPCEncoding

open CNOTProgram
open scoped Matrix

noncomputable section

variable {A C G : Type} [Group G] [Fintype G] [DecidableEq G]
  [Fintype A] [Fintype C] [DecidableEq A] [DecidableEq C]
variable {L : PairedLabels A G} {H : Matrix C A Bit}

namespace SystematicNativePivot

variable (P : SystematicNativePivot L H)

/-- Write the solution of the shifted pivot system into its target bank. -/
def syndromePivotProgram (T : ℕ) : CNOTProgram (C × G) (C × G) :=
  translationInverseAdder P.pivot 1 T

def rightSyndromePivotProgram (T : ℕ) : CNOTProgram (C × G) (C × G) :=
  rightTranslationInverseAdder P.pivot 1 T

theorem run_syndromePivotProgram (hG : IsPGroup 2 G) (j : ℕ)
    (h : inversePeriodBound G (Fintype.card C) (2 ^ j))
    (x y : Line C G) (w : Line C G × Line C G) :
    run (P.syndromePivotProgram (2 ^ j)) (x, y, w) =
      (x, y + (regularLineUnit P.pivot).symm x, w) := by
  rw [syndromePivotProgram, run_translationInverseAdder _ _ hG j h, regularLine_one]
  rfl

theorem run_rightSyndromePivotProgram (hG : IsPGroup 2 G) (j : ℕ)
    (h : inversePeriodBound G (Fintype.card C) (2 ^ j))
    (x y : Line C G) (w : Line C G × Line C G) :
    run (P.rightSyndromePivotProgram (2 ^ j)) (x, y, w) =
      (x, y + (rightRegularLineUnit P.pivot).symm x, w) := by
  have hOne : rightRegularLine (1 : Matrix C C (MonoidAlgebra Bit G)) = LinearMap.id := by
    exact map_one (rightRegularLineHom (B := C) (G := G))
  rw [rightSyndromePivotProgram, run_rightTranslationInverseAdder _ _ hG j h, hOne]
  change _ = (_, y + (rightRegularLineUnit P.pivot).symm.toLinearMap x, _)
  rw [rightRegularLineUnit_symm_toLinearMap, LinearMap.id_apply]

private theorem length_local_translationTerms_le (B : Matrix C C Bit) :
    (translationTerms (B.map (algebraMap Bit (MonoidAlgebra Bit G)))).length ≤ Fintype.card C ^ 2 := by
  have he := length_translationTerms_le (B.map (algebraMap Bit (MonoidAlgebra Bit G))) {1} (by
    intro c d g h
    change (MonoidAlgebra.single (1 : G) (B c d)).coeff g = 0
    simp only [Finset.mem_singleton] at h
    simp [Finsupp.single_apply, Ne.symm h])
  simpa only [Finset.card_singleton, mul_one, pow_two] using he

theorem syndromePivotProgram_resources (T : ℕ) :
    let d := Fintype.card C ^ 2
    let c := d * Fintype.card A
    (P.syndromePivotProgram T).gateCount ≤ (4 * T * c + 2 * d + 2 * Fintype.card C) * Fintype.card G ∧
      (P.syndromePivotProgram T).length ≤ 4 * T * c + 2 * d + 2 := by
  let N := inverseAugmentationUnit P.pivot
  let B : Matrix C C Bit := ((Units.map (augmentation (E := G)).toRingHom.mapMatrix.toMonoidHom P.pivot)⁻¹).val
  have hN : N.val = B.map (algebraMap Bit (MonoidAlgebra Bit G)) := rfl
  have hU := normalizedShiftedBlock_terms_le L H (P.localChange.val.submatrix id P.second) B
  rw [← hN, ← P.pivot_eq, ← pow_two] at hU
  have hV : (translationTerms (N.val * 1)).length ≤ Fintype.card C ^ 2 := by
    rw [mul_one, hN]
    exact length_local_translationTerms_le B
  dsimp only [syndromePivotProgram, translationInverseAdder]
  constructor
  · rw [gateCount_translation_inverseAdder]
    exact Nat.mul_le_mul_right _ (Nat.add_le_add_right
      (Nat.add_le_add (Nat.mul_le_mul_left _ hU) (Nat.mul_le_mul_left _ hV)) _)
  · rw [depth_inverseAdder, translationLayers_length, translationLayers_length]
    exact Nat.add_le_add_right (Nat.add_le_add (Nat.mul_le_mul_left _ hU) (Nat.mul_le_mul_left _ hV)) _

theorem rightSyndromePivotProgram_resources (T : ℕ) :
    let d := Fintype.card C ^ 2
    let c := d * Fintype.card A
    (P.rightSyndromePivotProgram T).gateCount ≤ (4 * T * c + 2 * d + 2 * Fintype.card C) * Fintype.card G ∧
      (P.rightSyndromePivotProgram T).length ≤ 4 * T * c + 2 * d + 2 := by
  have hc := rightTranslationInverseAdder_same_cost (I := C) P.pivot 1 T
  change (P.rightSyndromePivotProgram T).gateCount = (P.syndromePivotProgram T).gateCount ∧
    (P.rightSyndromePivotProgram T).length = (P.syndromePivotProgram T).length at hc
  rw [hc.1, hc.2]
  exact P.syndromePivotProgram_resources T

end SystematicNativePivot

end

end QLDPCEncoding
