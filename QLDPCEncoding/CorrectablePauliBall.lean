import QLDPCEncoding.PauliCosetEnergy

/-!
# Syndrome injectivity on a correctable Pauli ball

Each low-weight class is identified by its literal syndrome when twice
the radius is below the semantic Pauli distance of the CSS code.
-/

namespace QLDPCEncoding

open QEC.Coding QEC.Coding.PauliSymplectic QEC.Coding.StabilizerCode

noncomputable section

variable {I κZ κX : Type} [Fintype I] [DecidableEq I] [Fintype κZ] [Fintype κX]
variable (P : Bits I →ₗ[Bit] Bits κZ) (Q : Bits I →ₗ[Bit] Bits κX)
variable (horth : ∀ p q, wordPairing (parityCheckRow P p) (parityCheckRow Q q) = 0)

local notation "SX" => LinearCode.carrier (parityCheckRowCode Q)
local notation "SZ" => LinearCode.carrier (parityCheckRowCode P)
local notation "Ω" => CSSPauliCoset SX SZ

theorem cssCosetWeight_ge_of_logical {d : ℕ}
    (hd : SemanticStabilizerDistance (binaryCSSSourceValidStabilizerOfParityChecks P Q horth) d)
    (e : Ω) (hs : cssCosetSyndrome P Q horth e = 0) (he : e ≠ 0) : d ≤ cssCosetWeight SX SZ e := by
  obtain ⟨⟨x, z⟩, hm, hw⟩ := exists_minimumPauliRepresentative SX SZ e
  let E := pauliOfComponents x z
  have hs' : Sum.elim (P x) (Q z) = 0 := by
    rwa [← hm, cssCosetSyndrome_mk] at hs
  have hx : x ∈ P.ker := LinearMap.mem_ker.mpr (funext fun p => congrFun hs' (Sum.inl p))
  have hz : z ∈ Q.ker := LinearMap.mem_ker.mpr (funext fun q => congrFun hs' (Sum.inr q))
  have hn := (inBinaryNormalizer_binaryCSSStabilizerCodeOfParityChecks_iff P Q horth E).mpr ⟨hx, hz⟩
  have hout : ¬ (binaryCSSStabilizerCodeOfParityChecks P Q horth).InGeneratedGroupUpToSign E := by
    intro h
    have hv := (inGeneratedGroupUpToSign_binaryCSSStabilizerCodeOfParityChecks_iff P Q horth E).mp h
    exact he (hm.symm.trans ((Submodule.Quotient.mk_eq_zero _).mpr hv))
  obtain ⟨_, _, _, _, hmin⟩ := (semanticStabilizerDistance_iff_minWeight_inBinaryNormalizer_diff _ d).mp hd
  exact (hmin E hn hout).trans_eq hw

theorem cssCosetSyndrome_injOn_smallWeight {d r : ℕ}
    (hd : SemanticStabilizerDistance (binaryCSSSourceValidStabilizerOfParityChecks P Q horth) d)
    (hr : 2 * r < d) :
    Set.InjOn (cssCosetSyndrome P Q horth) {e : Ω | cssCosetWeight SX SZ e ≤ r} := by
  intro x hx y hy hs
  have hzero : cssCosetSyndrome P Q horth (x + y) = 0 := by
    rw [map_add, hs, binary_add_self]
  have hw := (cssCosetWeight_add_le SX SZ x y).trans (Nat.add_le_add hx hy)
  have h : x + y = 0 := by
    by_contra hn
    have hdist := cssCosetWeight_ge_of_logical P Q horth hd (x + y) hzero hn
    omega
  simpa only [add_assoc, binary_add_self, add_zero, zero_add] using congrArg (· + y) h

end

end QLDPCEncoding
