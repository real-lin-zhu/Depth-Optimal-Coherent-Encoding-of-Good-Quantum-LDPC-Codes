import QLDPCEncoding.BinaryFourierBasis
import QEC.Semantics.Core.Subsystem
import Mathlib.Data.Matrix.Block

/-!
# The binary Fourier basis is a product basis

The character sign and normalization factor split along every
selected/complement partition of the physical qubits.
-/

namespace QLDPCEncoding

open QEC.Coding QEC.Coding.PauliSymplectic QEC.Semantics
open scoped TensorProduct

noncomputable section

variable {I : Type} [Fintype I] [DecidableEq I]

private theorem fourier_overlap (x y : Bits I) :
    inner ℂ (EuclideanSpace.basisFun (Qubit.Bitstring I) ℂ y) (binaryFourierBasis x) =
      ((Real.sqrt (Fintype.card (Bits I) : ℝ))⁻¹ : ℝ) * binaryPhaseScalar (wordPairing x y) := by
  let label : Qubit.Bitstring I := y
  change inner ℂ (EuclideanSpace.basisFun (Qubit.Bitstring I) ℂ label) (binaryFourierBasis x) = _
  rw [binaryFourierBasis_apply, EuclideanSpace.basisFun_apply, EuclideanSpace.inner_single_left, map_one, one_mul]
  with_unfolding_all rfl

private theorem pairing_split (S : FiniteSubsystem I) (x y : Bits I) :
    wordPairing x y =
      wordPairing (F := Bit) (ι := S.SelectedCoordinates) (S.splitBitstring x).1 (S.splitBitstring y).1 +
      wordPairing (F := Bit) (ι := S.ComplementCoordinates) (S.splitBitstring x).2 (S.splitBitstring y).2 := by
  classical
  simp only [wordPairing_apply, dotProduct, FiniteSubsystem.splitBitstring]
  have h := (Fintype.sum_subtype_add_sum_subtype (fun j => j ∈ S.selected) (fun j => x j * y j)).symm
  have ht : Subtype.fintype (fun j => j ∈ S.selected) = Finset.Subtype.fintype S.selected :=
    Subsingleton.elim _ _
  rw [ht] at h
  exact h

private theorem fourier_card_split (S : FiniteSubsystem I) :
    Fintype.card (Bits I) = Fintype.card (Bits S.SelectedCoordinates) * Fintype.card (Bits S.ComplementCoordinates) := by
  simp only [Fintype.card_fun, ZMod.card, ← pow_add, S.card_selected_add_card_complement]

theorem binaryFourierBasis_factorizes (S : FiniteSubsystem I) (x : Bits I) :
    S.registerFactorization (binaryFourierBasis x) =
      (binaryFourierBasis (S.splitBitstring x).1) ⊗ₜ[ℂ] (binaryFourierBasis (S.splitBitstring x).2) := by
  let b := EuclideanSpace.basisFun (Qubit.Bitstring I) ℂ
  let bS := EuclideanSpace.basisFun (Qubit.Bitstring S.SelectedCoordinates) ℂ
  let bC := EuclideanSpace.basisFun (Qubit.Bitstring S.ComplementCoordinates) ℂ
  let bc := bS.tensorProduct bC
  apply bc.repr.injective
  apply PiLp.ext
  intro uv
  let y : Qubit.Bitstring I := S.recombineBitstring uv
  have hy : S.splitBitstring y = uv := S.bitstringFactorization.apply_symm_apply uv
  have hU : S.registerFactorization (b y) = bS uv.1 ⊗ₜ[ℂ] bC uv.2 := by
    rw [show b y = EuclideanSpace.basisFun (Qubit.Bitstring I) ℂ y from rfl,
      S.registerFactorization_apply_basis, hy]
  rw [bc.repr_apply_apply, bc.repr_apply_apply]
  change inner ℂ ((bS.tensorProduct bC) uv) (S.registerFactorization (binaryFourierBasis x)) =
    inner ℂ ((bS.tensorProduct bC) uv)
      ((binaryFourierBasis (S.splitBitstring x).1) ⊗ₜ[ℂ] (binaryFourierBasis (S.splitBitstring x).2))
  rw [OrthonormalBasis.tensorProduct_apply', TensorProduct.inner_tmul, ← hU, S.registerFactorization.map_inner]
  have hleft := fourier_overlap x y
  have hsel := fourier_overlap ((S.splitBitstring x).1 : Bits S.SelectedCoordinates) (uv.1 : Bits S.SelectedCoordinates)
  have hcomp := fourier_overlap ((S.splitBitstring x).2 : Bits S.ComplementCoordinates) (uv.2 : Bits S.ComplementCoordinates)
  rw [show inner ℂ (b y) (binaryFourierBasis x) = _ from hleft,
    show inner ℂ (bS uv.1) (binaryFourierBasis (S.splitBitstring x).1) = _ from hsel,
    show inner ℂ (bC uv.2) (binaryFourierBasis (S.splitBitstring x).2) = _ from hcomp,
    pairing_split S x y, hy, binaryPhaseScalar_add, fourier_card_split S, Nat.cast_mul,
    Real.sqrt_mul (by positivity), mul_inv_rev, Complex.ofReal_mul]
  ring

end

end QLDPCEncoding
