import QLDPCEncoding.HadamardInitialization
import QLDPCEncoding.OccupiedLines
import QLDPCEncoding.LineBudget

namespace QLDPCEncoding
open QEC.Coding QEC.Coding.PauliSymplectic QEC.Semantics FastLine
noncomputable section

variable {A C E F G : Type} [Group G] [Fintype G] [DecidableEq G]
  [Fintype A] [Fintype C] [Fintype E] [Fintype F] [DecidableEq A] [DecidableEq C]
  {L R : PairedLabels A G} {H J : Matrix C A Bit}
  (P : SystematicNativePivot L H) (Q : SystematicNativePivot R.reverseTranslations J)

local instance fastFreeSitesFintype {ι : Type} [Finite ι] (S T : Set ι) : Fintype (FreeSites S T) := Fintype.ofFinite _

theorem loadBound :
    (translationTerms P.loadBlock).length ≤
      Fintype.card C * (Fintype.card A - Fintype.card C) * Fintype.card A := by
  have h := normalizedShiftedBlock_terms_le L H
    (P.localChange.val.submatrix id (fun i : ↥P.inputLabels => i.val)) 1
  rw [← RingHom.mapMatrix_apply, map_one,Matrix.one_mul,P.inputLabels_card] at h
  exact h

set_option maxHeartbeats 900000 in
theorem nativeFromSchedule
    (KA : Module.Basis E Bit (LinearMap.ker H.mulVecLin))
    (KB : Module.Basis F Bit (LinearMap.ker J.mulVecLin))
    (a b : Cost)
    (layers : List (List (CNOT (Face A A G))))
    (hv : CNOT.ValidLayers layers)
    (hi : CNOT.linearRun layers.flatten = (systematicNormalizer P Q).symm.toLinearMap)
    (hg : layers.flatten.length ≤
        Fintype.card A * (4*a.gates + 2*(translationLayers (translationTerms P.loadBlock)).gateCount + 2*Fintype.card (C × G)) +
        Fintype.card A * (4*b.gates + 2*(rightTranslationLayers (translationTerms Q.loadBlock)).gateCount + 2*Fintype.card (C × G)) +
        (Fintype.card A * Fintype.card G) * (Fintype.card A * Fintype.card A) +
        (Fintype.card A * Fintype.card G) * (Fintype.card A * Fintype.card A))
    (hd : layers.length ≤
        Fintype.card A * (4*a.depth + 2*(translationLayers (translationTerms P.loadBlock)).length + 2) +
        Fintype.card A * (4*b.depth + 2*(rightTranslationLayers (translationTerms Q.loadBlock)).length + 2) +
        Fintype.card A * Fintype.card A + Fintype.card A * Fintype.card A) :
    let Δ := Fintype.card A
    let r := Fintype.card C
    let g := Fintype.card G
    let v := r * (Δ-r) * Δ
    Nat.card (FreeSites (systematicXSites P Q) (systematicZSites P Q)) = (Δ - 2 * r) ^ 2 * g ∧
      LinearMap.range ((coherent (CNOT.runPermutation layers.flatten)).toLinearEquiv.toLinearMap.comp
        ((hadamardLayer (systematicXSites P Q)).comp
          (zeroPadCoordinates (systematicXSites P Q) (systematicZSites P Q)))) =
        (binaryCSSStabilizerCodeOfParityChecks (nativeZChecks L R H J KA) (nativeXChecks L R H J KB)
          (nativeChecks_orthogonal L R H J KA KB)).code.carrier ∧
      Nat.card (systematicXSites P Q) + layers.flatten.length ≤
        4*Δ*(a.gates+b.gates) + (Δ^2 + 2*Δ*(2*v+2*r+Δ^2))*g ∧
      1 + layers.length ≤ 4*Δ*(a.depth+b.depth) + (1+2*Δ*(2*v+2)+2*Δ^2) := by
  intro Δ r g v
  refine ⟨by simpa only [pow_two] using systematic_card_free P Q,?_,?_,?_⟩
  · rw [← prepareCoordinates_eq_hadamardLayer]
    change LinearMap.range (((coherent (CNOT.runPermutation layers.flatten)).toLinearIsometry.comp
      (prepareCoordinates (systematicXSites P Q) (systematicZSites P Q))).toLinearMap) = _
    rw [systematicEncode_eq_of_circuit P Q layers hi]
    exact systematicEncode_range P Q KA KB
  · have hx : Nat.card (systematicXSites P Q) ≤ Fintype.card (Face A A G) := by
      rw [← Nat.card_eq_fintype_card]
      exact Nat.card_le_card_of_injective _ Subtype.val_injective
    rw [rightTranslationLayers_gateCount,translationLayers_gateCount,translationLayers_gateCount] at hg
    refine (Nat.add_le_add hx hg).trans ?_
    have h₁ := Nat.mul_le_mul_left Δ (Nat.mul_le_mul_right g (loadBound P))
    have h₂ := Nat.mul_le_mul_left Δ (Nat.mul_le_mul_right g (loadBound Q))
    simp only [Face,Fintype.card_prod]
    unfold v Δ r g at *
    nlinarith
  · rw [translationLayers_length,rightTranslationLayers_length] at hd
    refine (Nat.add_le_add_left hd 1).trans ?_
    have h₁ := Nat.mul_le_mul_left Δ (loadBound P)
    have h₂ := Nat.mul_le_mul_left Δ (loadBound Q)
    unfold v Δ r at *
    nlinarith

set_option maxHeartbeats 900000 in
/-- Theorem 1 reduced to the two regular inverse bounds. The parameters
c controls allocation only. The count includes the Hadamard layer. -/
theorem nativeFromFastLines
    (KA : Module.Basis E Bit (LinearMap.ker H.mulVecLin))
    (KB : Module.Basis F Bit (LinearMap.ker J.mulVecLin))
    (a b : Cost) (ha : Implements (regularLine (P.pivot⁻¹).val) a)
    (hb : Implements (regularLine (Q.pivot⁻¹).val) b)
    (c : ℕ) (hr : 2*Fintype.card C ≤ Fintype.card A)
    (hc : c + 2 ≤ 2*(Fintype.card A-1))
    (wa : a.work ≤ c*(Fintype.card C * Fintype.card G))
    (wb : b.work ≤ c*(Fintype.card C * Fintype.card G)) :
    let Δ := Fintype.card A
    let r := Fintype.card C
    let g := Fintype.card G
    let v := r * (Δ-r) * Δ
    ∃ layers : List (List (CNOT (Face A A G))),
      CNOT.ValidLayers layers ∧
      CNOT.linearRun layers.flatten = (systematicNormalizer P Q).symm.toLinearMap ∧
      Nat.card (FreeSites (systematicXSites P Q) (systematicZSites P Q)) = (Δ - 2 * r) ^ 2 * g ∧
      LinearMap.range ((coherent (CNOT.runPermutation layers.flatten)).toLinearEquiv.toLinearMap.comp
        ((hadamardLayer (systematicXSites P Q)).comp
          (zeroPadCoordinates (systematicXSites P Q) (systematicZSites P Q)))) =
        (binaryCSSStabilizerCodeOfParityChecks (nativeZChecks L R H J KA) (nativeXChecks L R H J KB)
          (nativeChecks_orthogonal L R H J KA KB)).code.carrier ∧
      Nat.card (systematicXSites P Q) + layers.flatten.length ≤
        4*Δ*(a.gates+b.gates) + (Δ^2 + 2*Δ*(2*v+2*r+Δ^2))*g ∧
      1 + layers.length ≤ 4*Δ*(a.depth+b.depth) + (1+2*Δ*(2*v+2)+2*Δ^2) := by
  intro Δ r g v
  have fits (x : Cost) (h : x.work ≤ c*(r*g)) :
      2*(r*g)+x.work ≤ (Δ-1)*(Δ*g) := by
    calc
      _ ≤ (c+2)*(r*g) := by rw [add_mul]; omega
      _ ≤ 2*(Δ-1)*(r*g) := Nat.mul_le_mul_right _ hc
      _ = (Δ-1)*(2*r*g) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hr)
  obtain ⟨layers,hv,hi,hg,hd⟩ := encoderFromLineCosts P Q a b ha hb
    (by simpa only [Fintype.card_prod] using fits a wa)
    (by simpa only [Fintype.card_prod] using fits b wb)
  exact ⟨layers,hv,hi,nativeFromSchedule P Q KA KB a b layers hv hi hg hd⟩

end
end QLDPCEncoding
