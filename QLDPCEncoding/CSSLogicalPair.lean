import QLDPCEncoding.Algebra
import QEC.Coding.CSS.Distance

/-!
# A conjugate pure-X and pure-Z logical pair

A semantic distance witness supplies a nontrivial logical. The CSS
component tests and the normalizer pairing then give a pure logical
in each sector whose binary pairing is one.
-/

namespace QLDPCEncoding

open QEC.Coding QEC.Coding.PauliSymplectic QEC.Coding.StabilizerCode

noncomputable section

variable {I κZ κX : Type} [Fintype I] [DecidableEq I] [Fintype κZ] [Fintype κX]
variable (P : Bits I →ₗ[Bit] Bits κZ) (Q : Bits I →ₗ[Bit] Bits κX)
variable (horth : ∀ p q, wordPairing (parityCheckRow P p) (parityCheckRow Q q) = 0)

theorem exists_css_logical_pair_of_semanticDistance {d : ℕ}
    (hd : SemanticStabilizerDistance (binaryCSSSourceValidStabilizerOfParityChecks P Q horth) d) :
    ∃ x z : Bits I, P x = 0 ∧ Q z = 0 ∧ wordPairing x z = 1 := by
  classical
  let C := binaryCSSStabilizerCodeOfParityChecks P Q horth
  obtain ⟨E, hN, hS, _, _⟩ := (semanticStabilizerDistance_iff_minWeight_inBinaryNormalizer_diff _ d).mp hd
  obtain ⟨hx, hz⟩ := (inBinaryNormalizer_binaryCSSStabilizerCodeOfParityChecks_iff P Q horth E).mp hN
  by_cases hxs : E.vector.xPart ∈ (parityCheckRowCode Q).carrier
  · let Z := cssZCheck E.vector.zPart
    have hZN : C.InBinaryNormalizer Z := (inBinaryNormalizer_binaryCSSStabilizerCodeOfParityChecks_iff P Q horth Z).mpr
      ⟨P.ker.zero_mem, hz⟩
    have hZS : ¬ C.InGeneratedGroupUpToSign Z := fun h =>
      hS ((inGeneratedGroupUpToSign_binaryCSSStabilizerCodeOfParityChecks_iff P Q horth E).mpr
        ⟨hxs, ((inGeneratedGroupUpToSign_binaryCSSStabilizerCodeOfParityChecks_iff P Q horth Z).mp h).2⟩)
    obtain ⟨F, hFN, hFZ⟩ := exists_inBinaryNormalizer_not_commutes C hZN hZS
    have hf := ((inBinaryNormalizer_binaryCSSStabilizerCodeOfParityChecks_iff P Q horth F).mp hFN).1
    refine ⟨F.vector.xPart, E.vector.zPart, LinearMap.mem_ker.mp hf, LinearMap.mem_ker.mp hz, ?_⟩
    apply zmod_two_eq_one_of_ne_zero
    simpa [Z, PauliSymplectic.Commutes, cssZCheck, symplecticForm, wordPairing_apply, dotProduct, mul_comm] using hFZ
  · let X := cssXCheck E.vector.xPart
    have hXN : C.InBinaryNormalizer X := (inBinaryNormalizer_binaryCSSStabilizerCodeOfParityChecks_iff P Q horth X).mpr
      ⟨hx, Q.ker.zero_mem⟩
    have hXS : ¬ C.InGeneratedGroupUpToSign X := fun h =>
      hxs ((inGeneratedGroupUpToSign_binaryCSSStabilizerCodeOfParityChecks_iff P Q horth X).mp h).1
    obtain ⟨F, hFN, hFX⟩ := exists_inBinaryNormalizer_not_commutes C hXN hXS
    have hf := ((inBinaryNormalizer_binaryCSSStabilizerCodeOfParityChecks_iff P Q horth F).mp hFN).2
    refine ⟨E.vector.xPart, F.vector.zPart, LinearMap.mem_ker.mp hx, LinearMap.mem_ker.mp hf, ?_⟩
    apply zmod_two_eq_one_of_ne_zero
    simpa [X, PauliSymplectic.Commutes, cssXCheck, symplecticForm, wordPairing_apply, dotProduct] using hFX

end

end QLDPCEncoding
