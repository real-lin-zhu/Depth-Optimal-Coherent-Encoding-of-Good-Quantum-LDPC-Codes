import QLDPCEncoding.HadamardInitialization
import QLDPCEncoding.SystematicEncodingCircuit

/-!
# Finite encoder from the augmented rank tests

The rank tests select the systematic pivots on the same faces as the
native check lists. The encoder starts with the logical input on the
free sites and uses one Hadamard layer followed by the CNOT schedule.
-/

namespace QLDPCEncoding

open QEC.Coding QEC.Coding.PauliSymplectic QEC.Semantics

noncomputable section

variable {A C E F G : Type} [Group G] [Fintype G] [DecidableEq G]
  [Fintype A] [Fintype C] [Fintype E] [Fintype F] [DecidableEq A] [DecidableEq C]

local instance {ι : Type} [Finite ι] (S T : Set ι) : Fintype (FreeSites S T) := Fintype.ofFinite _

/-- With equal label and row counts in both directions, either dyadic
period choice yields a finite on-block circuit for the exact signed code. -/
theorem exists_nativeCNOTEncoder (L R : PairedLabels A G) (H J : Matrix C A Bit)
    (KA : Module.Basis E Bit (LinearMap.ker H.mulVecLin))
    (KB : Module.Basis F Bit (LinearMap.ker J.mulVecLin)) (hG : IsPGroup 2 G)
    (hL : Function.Surjective (augmentedEndpointStack L H).mulVec)
    (hR : Function.Surjective (augmentedEndpointStack R J).mulVec) (j : ℕ)
    (hT : inversePeriodBound G (Fintype.card C) (2 ^ j)) :
    let Δ := Fintype.card A
    let r := Fintype.card C
    let g := Fintype.card G
    let T := 2 ^ j
    let cU := r * r * Δ
    let cV := r * (Δ - r) * Δ
    ∃ (P : SystematicNativePivot L H) (Q : SystematicNativePivot R.reverseTranslations J)
        (layers : List (List (CNOT (Face A A G)))),
      CNOT.ValidLayers layers ∧
      Nat.card (FreeSites (systematicXSites P Q) (systematicZSites P Q)) = (Δ - 2 * r) ^ 2 * g ∧
      LinearMap.range ((coherent (CNOT.runPermutation layers.flatten)).toLinearIsometry.comp
        (prepareCoordinates (systematicXSites P Q) (systematicZSites P Q))).toLinearMap =
        (binaryCSSStabilizerCodeOfParityChecks (nativeZChecks L R H J KA) (nativeXChecks L R H J KB)
          (nativeChecks_orthogonal L R H J KA KB)).code.carrier ∧
      layers.flatten.length ≤ 2 * Δ * g * (Δ ^ 2 + 4 * T * cU + 2 * cV + 2 * r) ∧
      layers.length ≤ 2 * Δ ^ 2 + 16 * T * cU + 8 * (cV + 1) := by
  obtain ⟨P⟩ := exists_systematicNativePivot hG L H hL
  have hR' : Function.Surjective (augmentedEndpointStack R.reverseTranslations J).mulVec := hR
  obtain ⟨Q⟩ := exists_systematicNativePivot hG R.reverseTranslations J hR'
  obtain ⟨layers, hv, hrun, hg, hd⟩ := exists_systematicEncodingCircuit P Q hG j j hT hT
  refine ⟨P, Q, layers, hv, ?_, ?_, ?_, ?_⟩
  · simpa only [pow_two] using systematic_card_free P Q
  · rw [systematicEncode_eq_of_circuit P Q layers hrun]
    exact systematicEncode_range P Q KA KB
  · let Δ := Fintype.card A
    let g := Fintype.card G
    have hc := Nat.add_le_add
      (Nat.add_le_add_right (Nat.mul_le_mul_left Δ (P.inverseProgram_resources (2 ^ j)).1) (Δ * g * (Δ * Δ)))
      (Nat.add_le_add_right (Nat.mul_le_mul_left Δ (Q.inverseProgram_resources (2 ^ j)).1) (Δ * g * (Δ * Δ)))
    refine hg.trans (hc.trans ?_)
    apply le_of_eq
    dsimp only [Δ, g]
    ring
  · have hc := Nat.add_le_add
      (Nat.add_le_add_right (Nat.mul_le_mul_left 2 (P.inverseProgram_resources (2 ^ j)).2)
        (Fintype.card A * Fintype.card A))
      (Nat.add_le_add_right (Nat.mul_le_mul_left 2 (Q.inverseProgram_resources (2 ^ j)).2)
        (Fintype.card A * Fintype.card A))
    refine hd.trans (hc.trans ?_)
    apply le_of_eq
    ring

/-- Finite, ancilla-free encoding into the literal signed CSS space. The
resource counts include every Hadamard and CNOT after input placement. -/
theorem exists_nativeHadamardCNOTEncoder (L R : PairedLabels A G) (H J : Matrix C A Bit)
    (KA : Module.Basis E Bit (LinearMap.ker H.mulVecLin))
    (KB : Module.Basis F Bit (LinearMap.ker J.mulVecLin)) (hG : IsPGroup 2 G)
    (hL : Function.Surjective (augmentedEndpointStack L H).mulVec)
    (hR : Function.Surjective (augmentedEndpointStack R J).mulVec) (j : ℕ)
    (hT : inversePeriodBound G (Fintype.card C) (2 ^ j)) :
    let Δ := Fintype.card A
    let r := Fintype.card C
    let g := Fintype.card G
    let T := 2 ^ j
    let cU := r * r * Δ
    let cV := r * (Δ - r) * Δ
    ∃ (P : SystematicNativePivot L H) (Q : SystematicNativePivot R.reverseTranslations J)
        (layers : List (List (CNOT (Face A A G)))),
      CNOT.ValidLayers layers ∧
      Nat.card (FreeSites (systematicXSites P Q) (systematicZSites P Q)) = (Δ - 2 * r) ^ 2 * g ∧
      LinearMap.range ((coherent (CNOT.runPermutation layers.flatten)).toLinearEquiv.toLinearMap.comp
        ((hadamardLayer (systematicXSites P Q)).comp
          (zeroPadCoordinates (systematicXSites P Q) (systematicZSites P Q)))) =
        (binaryCSSStabilizerCodeOfParityChecks (nativeZChecks L R H J KA) (nativeXChecks L R H J KB)
          (nativeChecks_orthogonal L R H J KA KB)).code.carrier ∧
      Nat.card (systematicXSites P Q) + layers.flatten.length ≤
        Δ ^ 2 * g + 2 * Δ * g * (Δ ^ 2 + 4 * T * cU + 2 * cV + 2 * r) ∧
      1 + layers.length ≤ 1 + (2 * Δ ^ 2 + 16 * T * cU + 8 * (cV + 1)) := by
  obtain ⟨P, Q, layers, hv, hk, hr, hg, hd⟩ := exists_nativeCNOTEncoder L R H J KA KB hG hL hR j hT
  refine ⟨P, Q, layers, hv, hk, ?_, ?_, Nat.add_le_add_left hd 1⟩
  · rw [← prepareCoordinates_eq_hadamardLayer]
    exact hr
  · have hc : Nat.card (systematicXSites P Q) ≤ Fintype.card (Face A A G) := by
      rw [← Nat.card_eq_fintype_card]
      exact Nat.card_le_card_of_injective _ Subtype.val_injective
    rw [Fintype.card_prod, Fintype.card_prod, ← mul_assoc, ← pow_two] at hc
    exact Nat.add_le_add hc hg

end

end QLDPCEncoding
