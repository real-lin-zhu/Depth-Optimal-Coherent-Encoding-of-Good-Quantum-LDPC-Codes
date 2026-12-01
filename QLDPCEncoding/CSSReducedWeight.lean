import QLDPCEncoding.Algebra
import QEC.Coding.CSS.Distance
import QEC.Coding.ExpanderCodes.LocallyMinimalDistance

/-!
# Reduced Pauli weight and its CSS components

The product of the two row spaces is the stabilizer space after passing
to the X and Z coordinates. Its reduced weight uses the union of their
supports, as in Lean-QECert's binary Pauli weight.
-/

namespace QLDPCEncoding

open QEC.Coding QEC.Coding.LocallyMinimalDistance QEC.Coding.PauliSymplectic

noncomputable section

variable {I : Type} [Fintype I] [DecidableEq I]

def pauliOfComponents (x z : Bits I) : Binary I := ⟨0, ⟨x, z⟩⟩

def pauliPairWeight (p : Bits I × Bits I) : ℕ := weight (pauliOfComponents p.1 p.2)

/-- Minimum physical Pauli weight after adding a like-type stabilizer to
each component. The support of the resulting Pauli is counted once. -/
def cssReducedWeight (SX SZ : Submodule Bit (Bits I)) (e : Binary I) : ℕ :=
  cosetWeight pauliPairWeight (SX.prod SZ).toAddSubgroup (e.vector.xPart, e.vector.zPart)

theorem cssReducedWeight_eq_generated {Z X : Type} [Fintype Z] [Fintype X]
    (P : Bits I →ₗ[Bit] Bits Z) (Q : Bits I →ₗ[Bit] Bits X)
    (horth : ∀ p q, wordPairing (parityCheckRow P p) (parityCheckRow Q q) = 0) (e : Binary I) :
    cssReducedWeight (parityCheckRowCode Q).carrier (parityCheckRowCode P).carrier e =
      sInf {k : ℕ | ∃ s : Binary I, (binaryCSSStabilizerCodeOfParityChecks P Q horth).InGeneratedGroupUpToSign s ∧
        weight (binaryMul e s) = k} := by
  unfold cssReducedWeight cosetWeight
  congr 1
  ext k
  constructor
  · rintro ⟨s, hs, hw⟩
    let p := pauliOfComponents s.1 s.2
    exact ⟨p, (inGeneratedGroupUpToSign_binaryCSSStabilizerCodeOfParityChecks_iff P Q horth p).mpr hs, hw⟩
  · rintro ⟨s, hs, hw⟩
    exact ⟨(s.vector.xPart, s.vector.zPart),
      (inGeneratedGroupUpToSign_binaryCSSStabilizerCodeOfParityChecks_iff P Q horth s).mp hs, hw⟩

theorem component_cosetWeights_le (SX SZ : Submodule Bit (Bits I)) (e : Binary I) :
    cosetWeight HammingWeight SX.toAddSubgroup e.vector.xPart ≤ cssReducedWeight SX SZ e ∧
      cosetWeight HammingWeight SZ.toAddSubgroup e.vector.zPart ≤ cssReducedWeight SX SZ e := by
  obtain ⟨s, hs, hw⟩ := exists_minimal_coset_representative pauliPairWeight (SX.prod SZ).toAddSubgroup
    (e.vector.xPart, e.vector.zPart)
  have hs' : s.1 ∈ SX ∧ s.2 ∈ SZ := hs
  let p := pauliOfComponents (e.vector.xPart + s.1) (e.vector.zPart + s.2)
  have hp : weight p = cssReducedWeight SX SZ e := hw
  refine ⟨?_, ?_⟩
  · have hx : cosetWeight HammingWeight SX.toAddSubgroup e.vector.xPart ≤ HammingWeight p.vector.xPart :=
      Nat.sInf_le ⟨s.1, hs'.1, rfl⟩
    exact hx.trans ((hammingWeight_xPart_le_weight p).trans_eq hp)
  · have hz : cosetWeight HammingWeight SZ.toAddSubgroup e.vector.zPart ≤ HammingWeight p.vector.zPart :=
      Nat.sInf_le ⟨s.2, hs'.2, rfl⟩
    exact hz.trans ((hammingWeight_zPart_le_weight p).trans_eq hp)

theorem cssReducedWeight_le_sum (SX SZ : Submodule Bit (Bits I)) (e : Binary I) :
    cssReducedWeight SX SZ e ≤ cosetWeight HammingWeight SX.toAddSubgroup e.vector.xPart +
      cosetWeight HammingWeight SZ.toAddSubgroup e.vector.zPart := by
  obtain ⟨x, hx, wx⟩ := exists_minimal_coset_representative HammingWeight SX.toAddSubgroup e.vector.xPart
  obtain ⟨z, hz, wz⟩ := exists_minimal_coset_representative HammingWeight SZ.toAddSubgroup e.vector.zPart
  let u := e.vector.xPart + x
  let v := e.vector.zPart + z
  have hcoset : cssReducedWeight SX SZ e ≤ weight (pauliOfComponents u v) :=
    Nat.sInf_le ⟨(x, z), ⟨hx, hz⟩, rfl⟩
  have hweight : weight (pauliOfComponents u v) = weight (binaryMul (cssXCheck u) (cssZCheck v)) := by
    simp [weight, support, xSupport, zSupport, pauliOfComponents, binaryMul]
  rw [hweight] at hcoset
  exact hcoset.trans ((weight_binaryMul_le _ _).trans_eq
    (congrArg₂ (· + ·) ((weight_cssXCheck_eq_hammingWeight u).trans wx) ((weight_cssZCheck_eq_hammingWeight v).trans wz)))

theorem cosetHammingWeight_eq_zero_iff (S : Submodule Bit (Bits I)) (u : Bits I) :
    cosetWeight HammingWeight S.toAddSubgroup u = 0 ↔ u ∈ S := by
  constructor
  · intro h
    obtain ⟨c, hc, hw⟩ := exists_minimal_coset_representative HammingWeight S.toAddSubgroup u
    rw [h, HammingWeight_eq_zero_iff] at hw
    have hu : u = c := by
      simpa only [add_assoc, binary_add_self, add_zero, zero_add] using congrArg (· + c) hw
    exact hu.symm ▸ hc
  · intro hu
    exact Nat.eq_zero_of_le_zero (Nat.sInf_le ⟨u, hu, by rw [binary_add_self, HammingWeight_zero]⟩)

theorem cssReducedWeight_eq_zero_iff (SX SZ : Submodule Bit (Bits I)) (e : Binary I) :
    cssReducedWeight SX SZ e = 0 ↔ e.vector.xPart ∈ SX ∧ e.vector.zPart ∈ SZ := by
  constructor
  · intro h
    obtain ⟨hx, hz⟩ := component_cosetWeights_le SX SZ e
    exact ⟨(cosetHammingWeight_eq_zero_iff SX _).mp (Nat.eq_zero_of_le_zero (hx.trans_eq h)),
      (cosetHammingWeight_eq_zero_iff SZ _).mp (Nat.eq_zero_of_le_zero (hz.trans_eq h))⟩
  · rintro ⟨hx, hz⟩
    have h := cssReducedWeight_le_sum SX SZ e
    rw [(cosetHammingWeight_eq_zero_iff SX _).mpr hx, (cosetHammingWeight_eq_zero_iff SZ _).mpr hz, add_zero] at h
    exact Nat.eq_zero_of_le_zero h

theorem hammingWeight_sum_elim {K M : Type} [Fintype K] [Fintype M] (u : Bits K) (v : Bits M) :
    HammingWeight (Sum.elim u v) = HammingWeight u + HammingWeight v := by
  have he : hammingSupport (Sum.elim u v) = (hammingSupport u).disjSum (hammingSupport v) := by
    ext i
    cases i <;> simp [hammingSupport]
  simp only [HammingWeight, he, Finset.card_disjSum]

end

end QLDPCEncoding
