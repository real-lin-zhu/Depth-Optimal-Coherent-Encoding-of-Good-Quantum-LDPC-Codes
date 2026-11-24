import QLDPCEncoding.Lines

/-!
# Transport of the native endpoint check spaces

These are the individual summands in equation (2.1). They act on faces,
using the two line lifts on the same address register.
-/

namespace QLDPCEncoding

open QEC.Coding

noncomputable section

section Transpose

variable {ι κ τ : Type*} [Fintype ι] [Fintype κ] [Fintype τ]

abbrev transpose {ι κ : Type*} [Fintype ι] [Fintype κ]
    (L : Bits ι →ₗ[Bit] Bits κ) := wordLinearMapTranspose L

theorem transpose_eq (L : Bits ι →ₗ[Bit] Bits κ) (M : Bits κ →ₗ[Bit] Bits ι)
    (h : ∀ y x, wordPairing (M y) x = wordPairing y (L x)) : transpose L = M := by
  apply LinearMap.ext
  intro y
  apply sub_eq_zero.mp
  apply dotProduct_eq_zero_iff.mp
  intro x
  rw [sub_dotProduct]
  change wordPairing (transpose L y) x - wordPairing (M y) x = 0
  rw [wordPairing_wordLinearMapTranspose, h, sub_self]

theorem transpose_comp (L : Bits ι →ₗ[Bit] Bits κ) (M : Bits κ →ₗ[Bit] Bits τ) :
    transpose (M.comp L) = (transpose L).comp (transpose M) := by
  apply transpose_eq
  intro y x
  simp only [LinearMap.comp_apply, wordPairing_wordLinearMapTranspose]

@[simp] theorem transpose_id : transpose (LinearMap.id : Module.End Bit (Bits ι)) =
    LinearMap.id := by
  apply transpose_eq
  intro y x
  rfl

@[simp] theorem transpose_transpose (L : Bits ι →ₗ[Bit] Bits κ) :
    transpose (transpose L) = L := by
  apply transpose_eq
  intro x y
  rw [wordPairing_apply, dotProduct_comm (L x) y, ← wordPairing_apply,
    ← wordPairing_wordLinearMapTranspose, wordPairing_apply, dotProduct_comm, wordPairing_apply]

def transposeEquiv (L : Bits ι ≃ₗ[Bit] Bits κ) : Bits κ ≃ₗ[Bit] Bits ι :=
  LinearEquiv.ofLinearMap (transpose L.toLinearMap) (transpose L.symm.toLinearMap)
    (by rw [← transpose_comp, LinearEquiv.symm_comp, transpose_id])
    (by rw [← transpose_comp, LinearEquiv.comp_symm, transpose_id])

theorem map_ker_symm (L : Bits ι →ₗ[Bit] Bits τ) (E : Bits κ ≃ₗ[Bit] Bits ι) :
    (LinearMap.ker L).map E.symm.toLinearMap = LinearMap.ker (L.comp E.toLinearMap) := by
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    change L (E (E.symm y)) = 0
    simpa using LinearMap.mem_ker.mp hy
  · intro hx
    exact ⟨E x, LinearMap.mem_ker.mpr (LinearMap.mem_ker.mp hx), E.symm_apply_apply x⟩

end Transpose

variable {A B C D G : Type*} [Fintype A] [Fintype B] [Fintype C] [Fintype D] [Fintype G]

theorem transpose_leftLine (L : Line A G →ₗ[Bit] Line C G) :
    transpose (leftLine (B := B) L) = leftLine (transpose L) := by
  apply transpose_eq
  intro y x
  simp only [wordPairing_apply, dotProduct, Fintype.sum_prod_type, leftLine_apply]
  rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro b _
  simpa only [wordPairing_apply, dotProduct, Fintype.sum_prod_type] using
    wordPairing_wordLinearMapTranspose L (fun q => y (q.1, b, q.2))
      (fun q => x (q.1, b, q.2))

theorem transpose_rightLine (R : Line B G →ₗ[Bit] Line D G) :
    transpose (rightLine (A := A) R) = rightLine (transpose R) := by
  apply transpose_eq
  intro y x
  simp only [wordPairing_apply, dotProduct, Fintype.sum_prod_type, rightLine_apply]
  apply Finset.sum_congr rfl
  intro a _
  simpa only [wordPairing_apply, dotProduct, Fintype.sum_prod_type] using
    wordPairing_wordLinearMapTranspose R (fun q => y (a, q.1, q.2))
      (fun q => x (a, q.1, q.2))

/-- The X term uses the matched pair of endpoints. -/
def xTerm (Aₑ : Line A G →ₗ[Bit] Line C G) (Bₑ : Line B G →ₗ[Bit] Line D G) :
    Submodule Bit (Bits (Face A B G)) :=
  (LinearMap.ker (rightLine (A := C) Bₑ)).map (leftLine (transpose Aₑ))

/-- The Z term uses the opposite left endpoint. -/
def zTerm (Aₑ : Line A G →ₗ[Bit] Line C G) (Bₑ : Line B G →ₗ[Bit] Line D G) :
    Submodule Bit (Bits (Face A B G)) :=
  (LinearMap.ker (leftLine (B := D) Aₑ)).map (rightLine (transpose Bₑ))

/-- Normalization of X in the order (Q_A^	opoxtimes Q_B^{-1}). -/
def normalizeGrid (QA : Line A G ≃ₗ[Bit] Line A G) (QB : Line B G ≃ₗ[Bit] Line B G) :
    Bits (Face A B G) ≃ₗ[Bit] Bits (Face A B G) :=
  (rightEquiv QB.symm).trans (leftEquiv (transposeEquiv QA))

theorem transport_xTerm
    (Aₑ : Line A G →ₗ[Bit] Line C G) (Bₑ : Line B G →ₗ[Bit] Line D G)
    (QA : Line A G ≃ₗ[Bit] Line A G) (QB : Line B G ≃ₗ[Bit] Line B G)
    (hcomm : (rightLine QB.symm.toLinearMap).comp (leftLine (transpose Aₑ)) =
      (leftLine (transpose Aₑ)).comp (rightLine QB.symm.toLinearMap)) :
    (xTerm Aₑ Bₑ).map (normalizeGrid QA QB).toLinearMap =
      xTerm (Aₑ.comp QA.toLinearMap) (Bₑ.comp QB.toLinearMap) := by
  change ((LinearMap.ker (rightLine (A := C) Bₑ)).map (leftLine (transpose Aₑ))).map
      ((leftLine (transpose QA.toLinearMap)).comp (rightLine QB.symm.toLinearMap)) = _
  unfold xTerm
  rw [← Submodule.map_comp, LinearMap.comp_assoc, hcomm, ← LinearMap.comp_assoc,
    Submodule.map_comp]
  rw [show rightLine (A := C) QB.symm.toLinearMap =
      (rightEquiv (A := C) QB).symm.toLinearMap from rfl, map_ker_symm]
  rw [transpose_comp, leftLine_comp, rightLine_comp]
  rfl

theorem transport_zTerm
    (Aₑ : Line A G →ₗ[Bit] Line C G) (Bₑ : Line B G →ₗ[Bit] Line D G)
    (QA : Line A G ≃ₗ[Bit] Line A G) (QB : Line B G ≃ₗ[Bit] Line B G)
    (hchange : (leftLine QA.symm.toLinearMap).comp (rightLine (transpose QB.toLinearMap)) =
      (rightLine (transpose QB.toLinearMap)).comp (leftLine QA.symm.toLinearMap))
    (hcomm : (leftLine QA.symm.toLinearMap).comp (rightLine (transpose Bₑ)) =
      (rightLine (transpose Bₑ)).comp (leftLine QA.symm.toLinearMap)) :
    (zTerm Aₑ Bₑ).map (transpose (normalizeGrid QA QB).symm.toLinearMap) =
      zTerm (Aₑ.comp QA.toLinearMap) (Bₑ.comp QB.toLinearMap) := by
  change ((LinearMap.ker (leftLine (B := D) Aₑ)).map (rightLine (transpose Bₑ))).map
      (transpose ((rightLine QB.toLinearMap).comp (leftLine (transpose QA.symm.toLinearMap)))) = _
  unfold zTerm
  rw [transpose_comp, transpose_leftLine, transpose_rightLine, transpose_transpose, hchange,
    ← Submodule.map_comp, LinearMap.comp_assoc, hcomm, ← LinearMap.comp_assoc, Submodule.map_comp]
  rw [show leftLine (B := D) QA.symm.toLinearMap =
      (leftEquiv (B := D) QA).symm.toLinearMap from rfl, map_ker_symm]
  rw [transpose_comp, rightLine_comp, leftLine_comp]
  rfl

end

end QLDPCEncoding
