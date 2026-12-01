import QLDPCEncoding.Coordinates

/-!
# Coordinate rectangles with invertible pivot blocks

The endpoint ranks only require invertibility on the pivot coordinates.
An invertible change among check outputs there gives the same normalized
rectangle as a coordinate projection.
-/

namespace QLDPCEncoding

noncomputable section

private theorem ker_postcompose_equiv {I J K : Type*} (T : Bits I →ₗ[Bit] Bits J)
    (E : Bits J ≃ₗ[Bit] Bits K) : LinearMap.ker (E.toLinearMap.comp T) = LinearMap.ker T := by
  ext x
  simp only [LinearMap.mem_ker, LinearMap.comp_apply, LinearEquiv.coe_coe]
  constructor
  · intro h
    exact E.injective (h.trans (E.map_zero).symm)
  · intro h
    rw [h, map_zero]

variable {A B C D G : Type*} [Fintype A] [Fintype B] [Fintype C] [Fintype D] [Fintype G]

theorem xTerm_invertible_pivots (s : Finset A) (t : Finset B)
    (U : Line s G ≃ₗ[Bit] Line C G) (V : Line t G ≃ₗ[Bit] Line D G) :
    xTerm (U.toLinearMap.comp (selectLine s)) (V.toLinearMap.comp (selectLine t)) =
      xTerm (selectLine s) (selectLine t) := by
  let E := leftEquiv (B := B) (transposeEquiv U)
  have hker : LinearMap.ker (rightLine (A := C) (V.toLinearMap.comp (selectLine t))) =
      LinearMap.ker (rightLine (A := C) (selectLine t)) :=
    ker_postcompose_equiv (rightLine (A := C) (selectLine t)) (rightEquiv (A := C) V)
  have hmap : (LinearMap.ker (rightLine (A := C) (selectLine t))).map E.toLinearMap =
      LinearMap.ker (rightLine (A := ↥s) (selectLine t)) := by
    have he : (rightLine (A := C) (selectLine t)).comp E.symm.toLinearMap =
        (leftEquiv (B := ↥t) (transposeEquiv U)).symm.toLinearMap.comp
          (rightLine (A := ↥s) (selectLine t)) := rfl
    calc
      _ = (LinearMap.ker (rightLine (A := C) (selectLine t))).map E.symm.symm.toLinearMap := by
        rw [LinearEquiv.symm_symm]
      _ = LinearMap.ker ((rightLine (A := C) (selectLine t)).comp E.symm.toLinearMap) :=
        map_ker_symm _ E.symm
      _ = _ := by
        rw [he]
        exact ker_postcompose_equiv _ (leftEquiv (B := ↥t) (transposeEquiv U)).symm
  unfold xTerm
  rw [hker, transpose_comp, leftLine_comp, Submodule.map_comp]
  change ((LinearMap.ker (rightLine (A := C) (selectLine t))).map E.toLinearMap).map _ = _
  rw [hmap]

theorem zTerm_invertible_pivots (s : Finset A) (t : Finset B)
    (U : Line s G ≃ₗ[Bit] Line C G) (V : Line t G ≃ₗ[Bit] Line D G) :
    zTerm (U.toLinearMap.comp (selectLine s)) (V.toLinearMap.comp (selectLine t)) =
      zTerm (selectLine s) (selectLine t) := by
  let E := rightEquiv (A := A) (transposeEquiv V)
  have hker : LinearMap.ker (leftLine (B := D) (U.toLinearMap.comp (selectLine s))) =
      LinearMap.ker (leftLine (B := D) (selectLine s)) :=
    ker_postcompose_equiv (leftLine (B := D) (selectLine s)) (leftEquiv (B := D) U)
  have hmap : (LinearMap.ker (leftLine (B := D) (selectLine s))).map E.toLinearMap =
      LinearMap.ker (leftLine (B := ↥t) (selectLine s)) := by
    have he : (leftLine (B := D) (selectLine s)).comp E.symm.toLinearMap =
        (rightEquiv (A := ↥s) (transposeEquiv V)).symm.toLinearMap.comp
          (leftLine (B := ↥t) (selectLine s)) := rfl
    calc
      _ = (LinearMap.ker (leftLine (B := D) (selectLine s))).map E.symm.symm.toLinearMap := by
        rw [LinearEquiv.symm_symm]
      _ = LinearMap.ker ((leftLine (B := D) (selectLine s)).comp E.symm.toLinearMap) :=
        map_ker_symm _ E.symm
      _ = _ := by
        rw [he]
        exact ker_postcompose_equiv _ (rightEquiv (A := ↥s) (transposeEquiv V)).symm
  unfold zTerm
  rw [hker, transpose_comp, rightLine_comp, Submodule.map_comp]
  change ((LinearMap.ker (leftLine (B := D) (selectLine s))).map E.toLinearMap).map _ = _
  rw [hmap]

end

end QLDPCEncoding
