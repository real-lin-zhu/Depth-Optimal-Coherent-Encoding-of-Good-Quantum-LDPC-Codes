import QLDPCEncoding.Thermal
import QEC.Coding.CSS.GibbsSyndrome.Translation
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
# Simultaneous diagonalization of the literal checks

Linear syndrome sections select a Pauli that takes the ground sector to
any prescribed signed sector. Transporting one ground-space basis keeps
the same logical index in all sectors.
-/

namespace QLDPCEncoding

open QEC.Coding QEC.Coding.CSSGibbs QEC.Coding.PauliSymplectic QEC.Semantics

noncomputable section

variable {ι κZ κX : Type} [Fintype ι] [DecidableEq ι]
  [Fintype κZ] [DecidableEq κZ] [Fintype κX] [DecidableEq κX]
variable (P : Bits ι →ₗ[Bit] Bits κZ) (Q : Bits ι →ₗ[Bit] Bits κX)
  (horth : ∀ p q, wordPairing (parityCheckRow P p) (parityCheckRow Q q) = 0)
  (hP : Function.Surjective P) (hQ : Function.Surjective Q)

private def rightSection {κ : Type} (T : Bits ι →ₗ[Bit] Bits κ)
    (hT : Function.Surjective T) : Bits κ →ₗ[Bit] Bits ι :=
  (T.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hT)).choose

private theorem apply_rightSection {κ : Type} (T : Bits ι →ₗ[Bit] Bits κ)
    (hT : Function.Surjective T) (x : Bits κ) : T (rightSection T hT x) = x :=
  DFunLike.congr_fun
    (T.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hT)).choose_spec x

/-- Binary Pauli supports realizing the requested native check signs. -/
def syndromePauli (s : Bits (κZ ⊕ κX)) : Binary ι where
  phase := 0
  vector :=
    { xPart := rightSection P hP (s ∘ Sum.inl)
      zPart := rightSection Q hQ (s ∘ Sum.inr) }

include horth in
theorem syndromePauli_syndrome (s : Bits (κZ ⊕ κX)) :
    stabilizerSyndrome (binaryCSSParityCheckGenerators P Q) (syndromePauli P Q hP hQ s) = s := by
  rw [binaryCSSSyndrome_eq_classicalSyndromes P Q horth]
  funext j
  cases j <;> simp [syndromePauli, joinSyndrome, apply_rightSection]

abbrev SyndromeIndex :=
  Bits (κZ ⊕ κX) × Fin (multiplicity P Q)

instance : Nonempty (SyndromeIndex P Q) :=
  ⟨(0, ⟨0, multiplicity_pos P Q⟩)⟩

private def groundBasis : OrthonormalBasis (Fin (multiplicity P Q)) ℂ (sector P Q horth 0) :=
  (stdOrthonormalBasis ℂ (sector P Q horth 0)).reindex
    (finCongr (sector_zero_finrank P Q horth))

private def shiftedBasisVector (j : SyndromeIndex P Q) : Qubit.QubitRegister ι :=
  toHermitianQubitOperator (syndromePauli P Q hP hQ j.1) ((groundBasis P Q horth j.2).val)

private theorem shiftedBasisVector_fixed (j : SyndromeIndex P Q) :
    projector P Q horth j.1 (shiftedBasisVector P Q horth hP hQ j) =
      shiftedBasisVector P Q horth hP hQ j := by
  let E := syndromePauli P Q hP hQ j.1
  let v := groundBasis P Q horth j.2
  have h0 := (projector_isProj P Q horth 0).map_id v.val v.property
  have h := pauli_mul_projector_add P Q horth E 0
  have hs : stabilizerSyndrome (binaryCSSParityCheckGenerators P Q) E = j.1 :=
    syndromePauli_syndrome P Q horth hP hQ j.1
  rw [zero_add, hs] at h
  have he := DFunLike.congr_fun h v.val
  simpa only [Module.End.mul_apply, h0, E, v, shiftedBasisVector] using he.symm

private theorem inner_translated (E : Binary ι) (x y : Qubit.QubitRegister ι) :
    inner ℂ (toHermitianQubitOperator E x) (toHermitianQubitOperator E y) = inner ℂ x y := by
  rw [← LinearMap.adjoint_inner_right, adjoint_toHermitianQubitOperator_eq_self,
    ← Module.End.mul_apply, toHermitianQubitOperator_square, Module.End.one_apply]

private theorem shiftedBasis_orthonormal :
    Orthonormal ℂ (shiftedBasisVector P Q horth hP hQ) := by
  classical
  rw [orthonormal_iff_ite]
  rintro ⟨s, i⟩ ⟨t, j⟩
  by_cases hst : s = t
  · subst t
    rw [shiftedBasisVector, shiftedBasisVector, inner_translated]
    change inner ℂ (groundBasis P Q horth i) (groundBasis P Q horth j) = _
    simpa only [Prod.mk.injEq, true_and] using
      (orthonormal_iff_ite.mp (groundBasis P Q horth).orthonormal i j)
  · let x := shiftedBasisVector P Q horth hP hQ (s, i)
    let y := shiftedBasisVector P Q horth hP hQ (t, j)
    have hx := shiftedBasisVector_fixed P Q horth hP hQ (s, i)
    have hy := shiftedBasisVector_fixed P Q horth hP hQ (t, j)
    change projector P Q horth s x = x at hx
    change projector P Q horth t y = y at hy
    have hzero : projector P Q horth s y = 0 := by
      rw [← hy, ← Module.End.mul_apply, projector_mul_of_ne P Q horth s t hst, LinearMap.zero_apply]
    have hij : (s, i) ≠ (t, j) := fun e => hst (congrArg Prod.fst e)
    rw [if_neg hij]
    change inner ℂ x y = 0
    rw [← hx, ← LinearMap.adjoint_inner_right, projector_adjoint, hzero, inner_zero_right]

theorem checkRank_of_surjective {κ : Type} [Fintype κ] (T : Bits ι →ₗ[Bit] Bits κ)
    (hT : Function.Surjective T) : checkRank T = Fintype.card κ := by
  rw [checkRank, LinearMap.range_eq_top.mpr hT, finrank_top, finrank_word_eq_length]
  rfl

include horth hP hQ in
private theorem syndromeIndex_card :
    Fintype.card (SyndromeIndex P Q) = Module.finrank ℂ (Qubit.QubitRegister ι) := by
  have hm := checkRanks_le P Q horth
  rw [checkRank_of_surjective P hP, checkRank_of_surjective Q hQ] at hm
  rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fun, Fintype.card_sum, ZMod.card,
    Qubit.finrank_qubitRegister, CSSGibbs.multiplicity, checkRank_of_surjective P hP,
    checkRank_of_surjective Q hQ, ← pow_add]
  congr 1
  omega

/-- A physical orthonormal basis indexed by syndrome and logical labels. -/
def syndromeBasis : OrthonormalBasis (SyndromeIndex P Q) ℂ (Qubit.QubitRegister ι) :=
  (basisOfOrthonormalOfCardEqFinrank (shiftedBasis_orthonormal P Q horth hP hQ)
    (syndromeIndex_card P Q horth hP hQ)).toOrthonormalBasis (by
      simpa only [coe_basisOfOrthonormalOfCardEqFinrank] using
        shiftedBasis_orthonormal P Q horth hP hQ)

theorem check_on_syndromeBasis (j : SyndromeIndex P Q) (a : κZ ⊕ κX) :
    toQubitOperator (binaryCSSParityCheckGenerators P Q a)
        (syndromeBasis P Q horth hP hQ j) =
      binaryPhaseScalar (j.1 a) • syndromeBasis P Q horth hP hQ j := by
  have h : syndromeBasis P Q horth hP hQ j = shiftedBasisVector P Q horth hP hQ j := by
    simp [syndromeBasis]
  rw [h]
  exact (projector_fixed_iff P Q horth j.1 _).mp
    (shiftedBasisVector_fixed P Q horth hP hQ j) a

/-- The Hilbert-space change of basis for the simultaneous check eigenvalues. -/
def syndromeUnitary :
    EuclideanSpace ℂ (SyndromeIndex P Q) ≃ₗᵢ[ℂ] Qubit.QubitRegister ι :=
  (syndromeBasis P Q horth hP hQ).repr.symm

theorem syndromeUnitary_diagonalizes (j : SyndromeIndex P Q) (a : κZ ⊕ κX) :
    toQubitOperator (binaryCSSParityCheckGenerators P Q a)
      (syndromeUnitary P Q horth hP hQ (EuclideanSpace.basisFun _ ℂ j)) =
      binaryPhaseScalar (j.1 a) • syndromeUnitary P Q horth hP hQ
        (EuclideanSpace.basisFun _ ℂ j) := by
  simpa [syndromeUnitary] using check_on_syndromeBasis P Q horth hP hQ j a

end

end QLDPCEncoding
