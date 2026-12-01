import QLDPCEncoding.InvertibleEndpointPivots
import QLDPCEncoding.NativeCompatibility
import QLDPCEncoding.SystematicLine

/-!
# Encoding with the systematic line changes

The basis permutation uses the exact changes supplied by the local
matrices and inverse shears. The result is the full signed code of the
original tensor-basis checks.
-/

namespace QLDPCEncoding

open QEC.Coding QEC.Coding.PauliSymplectic QEC.Semantics

noncomputable section

variable {A B C D E F G : Type} [Group G]
  [Fintype A] [Fintype B] [Fintype C] [Fintype D] [Fintype E] [Fintype F] [Fintype G]
  [DecidableEq A] [DecidableEq B] [DecidableEq C] [DecidableEq D] [DecidableEq G]
variable {L : PairedLabels A G} {R : PairedLabels B G} {H : Matrix C A Bit} {J : Matrix D B Bit}

private theorem leftEndpoint_eq_regularBlock (i : Bool) :
    L.leftEndpoint H i = regularLine (endpointBlock L H i) := by
  apply LinearMap.ext
  intro x
  funext ⟨j, g⟩
  exact (regularLine_endpointBlock_apply L H i x j g).symm

theorem rightEndpoint_eq_regularBlock (i : Bool) :
    R.rightEndpoint J i = rightRegularLine (endpointBlock R.reverseTranslations J i) := by
  apply LinearMap.ext
  intro x
  funext ⟨j, g⟩
  exact (rightRegularLine_rightGroupStack_apply R J x i j g).symm

variable (P : SystematicNativePivot L H) (Q : SystematicNativePivot R.reverseTranslations J)

def systematicNormalizer : Bits (Face A B G) ≃ₗ[Bit] Bits (Face A B G) :=
  normalizeGrid P.leftChange Q.rightChange

abbrev systematicXSites : Set (Face A B G) :=
  xSites (P.pivotLabels false) (P.pivotLabels true) (Q.pivotLabels false) (Q.pivotLabels true)

abbrev systematicZSites : Set (Face A B G) :=
  zSites (P.pivotLabels false) (P.pivotLabels true) (Q.pivotLabels false) (Q.pivotLabels true)

theorem systematic_xTerm_normalizes (i : Bool) :
    (xTerm (L.leftEndpoint H i) (R.rightEndpoint J i)).map (systematicNormalizer P Q).toLinearMap =
      supportedOn {p : Face A B G | p.1 ∈ P.pivotLabels i ∧ p.2.1 ∉ Q.pivotLabels i} := by
  have hcross : (rightLine Q.rightChange.symm.toLinearMap).comp
        (leftLine (transpose (L.leftEndpoint H i))) =
      (leftLine (transpose (L.leftEndpoint H i))).comp (rightLine Q.rightChange.symm.toLinearMap) := by
    rw [leftEndpoint_eq_regularBlock]
    obtain ⟨M, hM⟩ := transpose_regularLine (endpointBlock L H i)
    rw [hM]
    exact (regularLines_commute M (Q.lineChangeUnit⁻¹).val).symm
  rw [systematicNormalizer, transport_xTerm _ _ _ _ hcross, P.leftEndpoint_after_change,
    rightEndpoint_eq_regularBlock, Q.rightRegularEndpoint_after_change,
    xTerm_invertible_pivots, xTerm_rectangle]

theorem systematic_zTerm_normalizes (i : Bool) :
    (zTerm (L.leftEndpoint H (!i)) (R.rightEndpoint J i)).map
        (transpose (systematicNormalizer P Q).symm.toLinearMap) =
      supportedOn {p : Face A B G | p.1 ∉ P.pivotLabels (!i) ∧ p.2.1 ∈ Q.pivotLabels i} := by
  have hchanges : (leftLine P.leftChange.symm.toLinearMap).comp
        (rightLine (transpose Q.rightChange.toLinearMap)) =
      (rightLine (transpose Q.rightChange.toLinearMap)).comp (leftLine P.leftChange.symm.toLinearMap) := by
    change (leftLine (regularLine (P.lineChangeUnit⁻¹).val)).comp
        (rightLine (transpose (rightRegularLine Q.lineChangeUnit.val))) = _
    obtain ⟨M, hM⟩ := transpose_rightRegularLine Q.lineChangeUnit.val
    change _ = (rightLine (transpose (rightRegularLine Q.lineChangeUnit.val))).comp
      (leftLine (regularLine (P.lineChangeUnit⁻¹).val))
    rw [hM]
    exact regularLines_commute (P.lineChangeUnit⁻¹).val M
  have hcross : (leftLine P.leftChange.symm.toLinearMap).comp (rightLine (transpose (R.rightEndpoint J i))) =
      (rightLine (transpose (R.rightEndpoint J i))).comp (leftLine P.leftChange.symm.toLinearMap) := by
    rw [rightEndpoint_eq_regularBlock]
    obtain ⟨M, hM⟩ := transpose_rightRegularLine (endpointBlock R.reverseTranslations J i)
    rw [hM]
    exact regularLines_commute (P.lineChangeUnit⁻¹).val M
  rw [systematicNormalizer, transport_zTerm _ _ _ _ hchanges hcross, P.leftEndpoint_after_change,
    rightEndpoint_eq_regularBlock, Q.rightRegularEndpoint_after_change,
    zTerm_invertible_pivots, zTerm_rectangle]

theorem systematic_x_normalizes (KB : Module.Basis F Bit (LinearMap.ker J.mulVecLin)) :
    ((parityCheckRowCode (nativeXChecks L R H J KB)).carrier).map (systematicNormalizer P Q).toLinearMap =
      supportedOn (systematicXSites P Q) := by
  rw [nativeXChecks_rowSpace, Submodule.map_sup, systematic_xTerm_normalizes, systematic_xTerm_normalizes,
    supportedOn_sup]
  rfl

theorem systematic_z_normalizes (KA : Module.Basis E Bit (LinearMap.ker H.mulVecLin)) :
    ((parityCheckRowCode (nativeZChecks L R H J KA)).carrier).map
        (transpose (systematicNormalizer P Q).symm.toLinearMap) = supportedOn (systematicZSites P Q) := by
  have h₀ := systematic_zTerm_normalizes P Q false
  have h₁ := systematic_zTerm_normalizes P Q true
  simp only [Bool.not_false, Bool.not_true] at h₀ h₁
  rw [nativeZChecks_rowSpace, Submodule.map_sup, h₀, h₁, supportedOn_sup]
  rfl

theorem systematic_card_free :
    Nat.card (FreeSites (systematicXSites P Q) (systematicZSites P Q)) =
      (Fintype.card A - 2 * Fintype.card C) * (Fintype.card B - 2 * Fintype.card D) * Fintype.card G :=
  card_freeSites _ _ _ _ P.pivotLabels_disjoint Q.pivotLabels_disjoint
    (P.card_pivotLabels false) (P.card_pivotLabels true)
    (Q.card_pivotLabels false) (Q.card_pivotLabels true)

local instance {ι : Type} [Finite ι] (S T : Set ι) : Fintype (FreeSites S T) := Fintype.ofFinite _

/-- Initialize the fixed rectangles and apply the inverse systematic normalizer. -/
def systematicEncode : Qubit.QubitRegister (FreeSites (systematicXSites P Q) (systematicZSites P Q))
    →ₗᵢ[ℂ] Qubit.QubitRegister (Face A B G) :=
  (coherent (systematicNormalizer P Q).toEquiv).symm.toLinearIsometry.comp
    (prepareCoordinates (systematicXSites P Q) (systematicZSites P Q))

set_option maxHeartbeats 600000 in
theorem systematicEncode_range (KA : Module.Basis E Bit (LinearMap.ker H.mulVecLin))
    (KB : Module.Basis F Bit (LinearMap.ker J.mulVecLin)) :
    LinearMap.range (systematicEncode P Q).toLinearMap =
      (binaryCSSStabilizerCodeOfParityChecks (nativeZChecks L R H J KA) (nativeXChecks L R H J KB)
        (nativeChecks_orthogonal L R H J KA KB)).code.carrier := by
  let X := parityCheckRowCode (nativeXChecks L R H J KB)
  let Z := parityCheckRowCode (nativeZChecks L R H J KA)
  have hdual : Z.carrier ≤ X.dual.carrier :=
    (parityCheckRows_orthogonal_iff_rowCode_le_dual _ _).mp (nativeChecks_orthogonal L R H J KA KB)
  have hsites : Disjoint (systematicXSites P Q) (systematicZSites P Q) :=
    sites_disjoint _ _ _ _ P.pivotLabels_disjoint Q.pivotLabels_disjoint
  let U := coherent (systematicNormalizer P Q).toEquiv
  let T := prepareCoordinates (systematicXSites P Q) (systematicZSites P Q)
  ext ψ
  change ψ ∈ LinearMap.range (systematicEncode P Q).toLinearMap ↔
    ψ ∈ (binaryCSSQuantumCodeOfDualLe X Z hdual).carrier
  have hn : U ψ ∈ LinearMap.range T.toLinearMap ↔ ψ ∈ (binaryCSSQuantumCodeOfDualLe X Z hdual).carrier := by
    have he := coherent_css_iff (systematicNormalizer P Q) X Z hdual ψ
    rw [mem_css_iff] at he
    change (∀ x ∈ X.carrier.map (systematicNormalizer P Q).toLinearMap,
        toQubitOperator (cssXCheck x) (U ψ) = U ψ) ∧
      (∀ z ∈ Z.carrier.map (transpose (systematicNormalizer P Q).symm.toLinearMap),
        toQubitOperator (cssZCheck z) (U ψ) = U ψ) ↔ _ at he
    dsimp only [X, Z] at he
    rw [systematic_x_normalizes, systematic_z_normalizes] at he
    rw [show T = prepareCoordinates _ _ from rfl, prepareCoordinates_range _ _ hsites, mem_css_iff]
    exact he
  rw [← hn]
  change ψ ∈ LinearMap.range (U.symm.toLinearIsometry.comp T).toLinearMap ↔
    U ψ ∈ LinearMap.range T.toLinearMap
  constructor
  · intro hψ
    obtain ⟨φ, hφ⟩ := LinearMap.mem_range.mp hψ
    change U.symm (T φ) = ψ at hφ
    refine LinearMap.mem_range.mpr ⟨φ, ?_⟩
    change T φ = U ψ
    rw [← hφ, U.apply_symm_apply]
  · intro hψ
    obtain ⟨φ, hφ⟩ := LinearMap.mem_range.mp hψ
    change T φ = U ψ at hφ
    exact LinearMap.mem_range.mpr ⟨φ, show U.symm (T φ) = ψ by rw [hφ, U.symm_apply_apply]⟩

end

end QLDPCEncoding
