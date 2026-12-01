import QLDPCEncoding.NativeSyndromeWrite
import QLDPCEncoding.SyndromeFlags

/-!
# The syndrome change of basis from the systematic encoder

The input has the original check labels and the encoder's free sites.
Controlled Pauli writing followed by check extraction gives the same
linear map as this unitary with all the flag qubits restored to zero.
-/

namespace QLDPCEncoding

open QEC.Coding QEC.Coding.CSSGibbs QEC.Coding.PauliSymplectic QEC.Semantics
open scoped TensorProduct

noncomputable section

set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 100000

variable {A B C D E F G : Type} [Group G]
  [Fintype A] [Fintype B] [Fintype C] [Fintype D] [Fintype E] [Fintype F] [Fintype G]
  [DecidableEq A] [DecidableEq B] [DecidableEq C] [DecidableEq D] [DecidableEq E] [DecidableEq F]
  [DecidableEq G]
variable {L : PairedLabels A G} {R : PairedLabels B G} {H : Matrix C A Bit} {J : Matrix D B Bit}
variable (P : SystematicNativePivot L H) (Q : SystematicNativePivot R.reverseTranslations J)
variable (KA : Module.Basis E Bit (LinearMap.ker H.mulVecLin))
  (KB : Module.Basis F Bit (LinearMap.ker J.mulVecLin))

local instance nativeSyndromeUnitaryFreeFintype : Fintype (SystematicFreeSites P Q) := Fintype.ofFinite _

local instance nativeSyndromeUnitaryFreeDecidableEq : DecidableEq (SystematicFreeSites P Q) :=
  inferInstanceAs (DecidableEq {p : Face A B G // p ∉ systematicXSites P Q ∪ systematicZSites P Q})

local notation "Σs" => NativeSyndromeSites E D C F G
local notation "Λ" => SystematicFreeSites P Q
local notation "ℋ" => Qubit.QubitRegister (Face A B G)
local notation "Hz" => nativeZChecks L R H J KA
local notation "Hx" => nativeXChecks L R H J KB
local notation "hCSS" => nativeChecks_orthogonal L R H J KA KB

private def writtenKet (j : Bits Σs × Bits Λ) : ℋ :=
  toQubitOperator (nativeSyndromeWritePauli P Q KA KB j.1) (systematicEncode P Q (ket Λ j.2))

private theorem writtenKet_projector (j : Bits Σs × Bits Λ) :
    projector Hz Hx hCSS j.1 (writtenKet P Q KA KB j) = writtenKet P Q KA KB j :=
  (projector_fixed_iff Hz Hx hCSS j.1 _).mpr
    (nativeSyndromeWrite_on_check P Q KA KB j.1 (ket Λ j.2))

private theorem writtenKet_orthonormal : Orthonormal ℂ (writtenKet P Q KA KB) := by
  rw [orthonormal_iff_ite]
  rintro ⟨s, x⟩ ⟨t, y⟩
  by_cases h : s = t
  · subst t
    let W := toQubitOperator (nativeSyndromeWritePauli P Q KA KB s)
    change inner ℂ (W (systematicEncode P Q (ket Λ x))) (W (systematicEncode P Q (ket Λ y))) = _
    rw [← LinearMap.adjoint_inner_right, ← LinearMap.comp_apply,
      toQubitOperator_adjoint_comp_self, Module.End.one_apply, (systematicEncode P Q).inner_map_map]
    let b : OrthonormalBasis (Bits Λ) ℂ (Qubit.QubitRegister Λ) :=
      EuclideanSpace.basisFun (Qubit.Bitstring Λ) ℂ
    have hxy : inner ℂ (ket Λ x) (ket Λ y) = if x = y then 1 else 0 := by
      with_unfolding_all exact b.inner_eq_ite x y
    simpa only [Prod.mk.injEq, true_and] using hxy
  · rw [if_neg (fun e => h (congrArg Prod.fst e))]
    let u := writtenKet P Q KA KB (s, x)
    let v := writtenKet P Q KA KB (t, y)
    have hu : projector Hz Hx hCSS s u = u := writtenKet_projector P Q KA KB (s, x)
    have hv : projector Hz Hx hCSS t v = v := writtenKet_projector P Q KA KB (t, y)
    have hz : projector Hz Hx hCSS s v = 0 := by
      rw [← hv, ← Module.End.mul_apply, projector_mul_of_ne Hz Hx hCSS s t h, LinearMap.zero_apply]
    change inner ℂ u v = 0
    rw [← hu, ← LinearMap.adjoint_inner_right, projector_adjoint, hz, inner_zero_right]

include P Q KA KB in
private theorem writtenKet_card : Fintype.card (Bits Σs × Bits Λ) = Module.finrank ℂ ℋ := by
  have hm : Fintype.card (Bits Λ) = CSSGibbs.multiplicity Hz Hx := by
    have hf : Module.finrank ℂ (Qubit.QubitRegister Λ) = Fintype.card (Bits Λ) := finrank_euclideanSpace
    rw [← hf, ← LinearMap.finrank_range_of_inj (systematicEncode P Q).injective,
      systematicEncode_range P Q KA KB]
    change Module.finrank ℂ (binaryCSSQuantumCodeOfDualLe (parityCheckRowCode Hx) (parityCheckRowCode Hz)
      ((parityCheckRows_orthogonal_iff_rowCode_le_dual Hz Hx).mp hCSS)).carrier = _
    rw [← sector_zero_eq_code Hz Hx hCSS, sector_zero_finrank]
  have hz : Function.Surjective Hz := fun y => ⟨nativeZSyndromeLift (L := L) Q KA y,
    DFunLike.congr_fun (nativeZChecks_comp_syndromeLift (L := L) Q KA) y⟩
  have hx : Function.Surjective Hx := fun y => ⟨nativeXSyndromeLift (R := R) P KB y,
    DFunLike.congr_fun (nativeXChecks_comp_syndromeLift (R := R) P KB) y⟩
  have hb := checkRanks_le Hz Hx hCSS
  rw [checkRank_of_surjective Hz hz, checkRank_of_surjective Hx hx] at hb
  rw [Fintype.card_prod, hm, Fintype.card_fun, Fintype.card_sum, ZMod.card,
    Qubit.finrank_qubitRegister, CSSGibbs.multiplicity, checkRank_of_surjective Hz hz,
    checkRank_of_surjective Hx hx, ← pow_add]
  congr 1
  omega

private def nativeWrittenBasis : OrthonormalBasis (Bits Σs × Bits Λ) ℂ ℋ :=
  (basisOfOrthonormalOfCardEqFinrank (writtenKet_orthonormal P Q KA KB)
    (writtenKet_card P Q KA KB)).toOrthonormalBasis (by
      simpa only [coe_basisOfOrthonormalOfCardEqFinrank] using writtenKet_orthonormal P Q KA KB)

/-- A unitary from the syndrome and logical input wires to physical faces. -/
def nativeSyndromeUnitary : Qubit.QubitRegister (Σs ⊕ Λ) ≃ₗᵢ[ℂ] ℋ :=
  (EuclideanSpace.basisFun (Qubit.Bitstring (Σs ⊕ Λ)) ℂ).equiv (nativeWrittenBasis P Q KA KB)
    (Equiv.sumArrowEquivProdArrow Σs Λ (Fin 2))

theorem nativeSyndromeUnitary_on_ket (w : Bits (Σs ⊕ Λ)) :
    nativeSyndromeUnitary P Q KA KB (ket (Σs ⊕ Λ) w) =
      toQubitOperator (nativeSyndromeWritePauli P Q KA KB (w ∘ Sum.inl))
        (systematicEncode P Q (ket Λ (w ∘ Sum.inr))) := by
  calc
    _ = nativeWrittenBasis P Q KA KB (w ∘ Sum.inl, w ∘ Sum.inr) :=
      OrthonormalBasis.equiv_apply_basis (EuclideanSpace.basisFun (Qubit.Bitstring (Σs ⊕ Λ)) ℂ)
        (nativeWrittenBasis P Q KA KB) (Equiv.sumArrowEquivProdArrow Σs Λ (Fin 2)) w
    _ = _ := by simp [nativeWrittenBasis, writtenKet]

/-- Conjugation by this unitary sends the original check to Z on its own flag. -/
theorem nativeSyndromeUnitary_diagonalizes (a : Σs) :
    let U := nativeSyndromeUnitary P Q KA KB
    let S := toQubitOperator (binaryCSSParityCheckGenerators Hz Hx a)
    U.symm.toLinearEquiv.toLinearMap.comp (S.comp U.toLinearEquiv.toLinearMap) =
      toQubitOperator (cssZCheck (Pi.single (Sum.inl a : Σs ⊕ Λ) 1)) := by
  dsimp only
  apply (EuclideanSpace.basisFun (Qubit.Bitstring (Σs ⊕ Λ)) ℂ).toBasis.ext
  intro w
  change Bits (Σs ⊕ Λ) at w
  let U := nativeSyndromeUnitary P Q KA KB
  let S := toQubitOperator (binaryCSSParityCheckGenerators Hz Hx a)
  change U.symm (S (U (ket (Σs ⊕ Λ) w))) =
    toQubitOperator (cssZCheck (Pi.single (Sum.inl a : Σs ⊕ Λ) 1)) (ket (Σs ⊕ Λ) w)
  have he : S (U (ket (Σs ⊕ Λ) w)) = binaryPhaseScalar (w (Sum.inl a)) • U (ket (Σs ⊕ Λ) w) := by
    dsimp only [U]
    with_unfolding_all rw [nativeSyndromeUnitary_on_ket P Q KA KB w]
    exact nativeSyndromeWrite_on_check P Q KA KB (w ∘ Sum.inl) (ket Λ (w ∘ Sum.inr)) a
  rw [he, map_smul, U.symm_apply_apply]
  with_unfolding_all rw [cssZCheck_apply_basis]
  simp [wordPairing_apply, dotProduct, Pi.single_apply] <;> rfl

/-- Encode the logical input and retain the input flag word beside it. -/
def nativeEncodeWithFlags : Qubit.QubitRegister (Σs ⊕ Λ) →ₗ[ℂ] (Qubit.QubitRegister Σs ⊗[ℂ] ℋ) :=
  (EuclideanSpace.basisFun (Qubit.Bitstring (Σs ⊕ Λ)) ℂ).toBasis.constr ℂ fun w =>
    ket Σs (w ∘ Sum.inl) ⊗ₜ[ℂ] systematicEncode P Q (ket Λ (w ∘ Sum.inr))

theorem nativeEncodeWithFlags_on_ket (w : Bits (Σs ⊕ Λ)) :
    nativeEncodeWithFlags P Q (ket (Σs ⊕ Λ) w) =
      ket Σs (w ∘ Sum.inl) ⊗ₜ[ℂ] systematicEncode P Q (ket Λ (w ∘ Sum.inr)) :=
  Module.Basis.constr_basis (EuclideanSpace.basisFun (Qubit.Bitstring (Σs ⊕ Λ)) ℂ).toBasis ℂ _ w

/-- The circuit identity is an equality of linear maps on the joint input. -/
theorem nativeSyndrome_write_erase :
    let S := fun a => toQubitOperator (binaryCSSParityCheckGenerators Hz Hx a)
    let W := flagControlledWord fun s => toQubitOperator (nativeSyndromeWritePauli P Q KA KB s)
    (extractNativeChecks S Finset.univ.toList).comp (W.comp (nativeEncodeWithFlags (E := E) (F := F) P Q)) =
      (TensorProduct.mk ℂ (Qubit.QubitRegister Σs) ℋ (ket Σs 0)).comp
        (nativeSyndromeUnitary P Q KA KB).toLinearEquiv.toLinearMap := by
  dsimp only
  apply (EuclideanSpace.basisFun (Qubit.Bitstring (Σs ⊕ Λ)) ℂ).toBasis.ext
  intro w
  change Bits (Σs ⊕ Λ) at w
  let S := fun a => toQubitOperator (binaryCSSParityCheckGenerators Hz Hx a)
  let W := flagControlledWord fun s => toQubitOperator (nativeSyndromeWritePauli P Q KA KB s)
  change extractNativeChecks S Finset.univ.toList (W (nativeEncodeWithFlags (E := E) (F := F) P Q
    (ket (Σs ⊕ Λ) w))) = ket Σs 0 ⊗ₜ[ℂ] nativeSyndromeUnitary P Q KA KB (ket (Σs ⊕ Λ) w)
  with_unfolding_all rw [nativeEncodeWithFlags_on_ket P Q w, nativeSyndromeUnitary_on_ket P Q KA KB w]
  dsimp only [W]
  rw [flagControlledWord_on_tmul]
  apply extractNativeChecks_erase _ _ (Finset.univ : Finset Σs).nodup_toList
    (fun a => Finset.mem_toList.mpr (Finset.mem_univ a))
  exact nativeSyndromeWrite_on_check P Q KA KB (w ∘ Sum.inl) (ket Λ (w ∘ Sum.inr))

end

end QLDPCEncoding
