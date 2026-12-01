import QLDPCEncoding.BinaryFourierBasis
import QLDPCEncoding.ClusterSyndromeSection
import QLDPCEncoding.MeasurementSpread
import QLDPCEncoding.SyndromeDressedPauli

/-!
# Separated Born events in a low-energy CSS state

The syndrome section makes the decoded parity constant on each
low-syndrome cluster. A conjugate pair of these parities provides
the two anticommuting observables for the spread argument.
-/

namespace QLDPCEncoding

open QEC.Coding QEC.Coding.CSSGibbs QEC.Coding.PauliSymplectic QEC.Semantics

noncomputable section

variable {I K : Type} [Fintype I] [DecidableEq I] [Fintype K]

/-- A total syndrome readout separates opposite corrected parities of
low-syndrome words by more than the soundness radius. -/
theorem exists_clusterSeparatedParity (P : Bits I →ₗ[Bit] Bits K) (S : Submodule Bit (Bits I))
    {radius C ε : ℝ} (hP : SmallWeightSoundness P S radius C)
    (hC : 0 ≤ C) (hε : 0 ≤ ε) (hr : 4 * C * ε ≤ radius)
    (a : Bits I) (ha : ∀ x ∈ S, wordPairing a x = 0) :
    ∃ lift : Bits K → Bits I, ∀ u v : Bits I,
      (HammingWeight (P u) : ℝ) ≤ ε → (HammingWeight (P v) : ℝ) ≤ ε →
      wordPairing a (u + lift (P u)) ≠ wordPairing a (v + lift (P v)) →
      radius < (HammingWeight (u + v) : ℝ) := by
  classical
  obtain ⟨lift, _, hconst⟩ := exists_clusterAlignedSyndromeSection P S hP hC hε hr
  let Seen := Set.range (fun u : LowSyndromeWords P ε => P u.val)
  let total (s : Bits K) : Bits I := if hs : s ∈ Seen then (lift ⟨s, hs⟩).val else 0
  refine ⟨total, fun u v hu hv hpar => ?_⟩
  apply lowSyndromeClusters_separated P S hP hC hε hr ⟨u, hu⟩ ⟨v, hv⟩
  intro hcl
  have hSeenU : P u ∈ Seen := ⟨⟨u, hu⟩, rfl⟩
  have hSeenV : P v ∈ Seen := ⟨⟨v, hv⟩, rfl⟩
  have h := hconst ⟨u, hu⟩ ⟨v, hv⟩ hcl
  have hrs : (u + total (P u)) + (v + total (P v)) ∈ S := by
    rw [show total (P u) = (lift ⟨P u, hSeenU⟩).val by simp only [total, dif_pos hSeenU],
      show total (P v) = (lift ⟨P v, hSeenV⟩).val by simp only [total, dif_pos hSeenV]]
    exact h
  have hsum := ha _ hrs
  rw [binaryPairing_add_right] at hsum
  apply hpar
  have he := congrArg (· + wordPairing a (v + total (P v))) hsum
  simpa only [add_assoc, binary_add_self, add_zero, zero_add] using he

def hasSeparatedBornEvents (p : Bits I → ℝ) (radius : ℝ) : Prop :=
  ∃ U V : Finset (Bits I), (1 : ℝ) / 16 ≤ ∑ u ∈ U, p u ∧
    (1 : ℝ) / 16 ≤ ∑ v ∈ V, p v ∧
    ∀ u ∈ U, ∀ v ∈ V, radius < (HammingWeight (u + v) : ℝ)

variable {κZ κX : Type} [Fintype κZ] [Fintype κX] [DecidableEq κZ] [DecidableEq κX]
variable (P : Bits I →ₗ[Bit] Bits κZ) (Q : Bits I →ₗ[Bit] Bits κX)
variable (horth : ∀ p q, wordPairing (parityCheckRow P p) (parityCheckRow Q q) = 0)

local notation "SX" => LinearCode.carrier (parityCheckRowCode (ι := I) Q)
local notation "SZ" => LinearCode.carrier (parityCheckRowCode (ι := I) P)
local notation "Reg" => Qubit.QubitRegister I
local notation "Syn" => Bits (κZ ⊕ κX)
local notation "bZ" => EuclideanSpace.basisFun (Word (ZMod 2) I) ℂ
local notation "bX" => binaryFourierBasis (I := I)
local notation "checks" => binaryCSSParityCheckGenerators P Q

theorem parityCheckRow_wordPairing {K : Type} [Fintype K] (M : Bits I →ₗ[Bit] Bits K) (a : K) (x : Bits I) :
    wordPairing (parityCheckRow M a) x = M x a := by
  classical
  rw [parityCheckRow, wordPairing_wordLinearMapTranspose]
  simp [wordPairing_apply]

private theorem kernel_annihilates_rows {K : Type} [Fintype K] (M : Bits I →ₗ[Bit] Bits K)
    (a : Bits I) (ha : M a = 0) :
    ∀ x ∈ (parityCheckRowCode M).carrier, wordPairing a x = 0 := by
  have hd : a ∈ (parityCheckRowCode M).dual.carrier := by
    rw [parityCheckRowCode_dual_eq_kernelCode]
    exact LinearMap.mem_ker.mpr ha
  exact ((parityCheckRowCode M).mem_dual a).mp hd

include horth in
/-- Low-syndrome mass in both product bases forces two separated
events in one of the two bases. The density may be mixed. -/
theorem css_lowSyndrome_measurement_spread
    (x z : Bits I) (hx : P x = 0) (hz : Q z = 0) (hpair : wordPairing x z = 1)
    {radius C ε : ℝ} (hP : SmallWeightSoundness P SX radius C) (hQ : SmallWeightSoundness Q SZ radius C)
    (hC : 0 ≤ C) (hε : 0 ≤ ε) (hr : 4 * C * ε ≤ radius) (ρ : DensityOperator Reg)
    (hZ : (∑ w ∈ Finset.univ.filter (fun w : Bits I => ε < HammingWeight (P w)), basisBornProbability bZ ρ w) ≤ 1 / 16)
    (hX : (∑ w ∈ Finset.univ.filter (fun w : Bits I => ε < HammingWeight (Q w)), basisBornProbability bX ρ w) ≤ 1 / 16) :
    hasSeparatedBornEvents (basisBornProbability bZ ρ) radius ∨
      hasSeparatedBornEvents (basisBornProbability bX ρ) radius := by
  classical
  obtain ⟨liftZ, hlZ⟩ := exists_clusterSeparatedParity P SX hP hC hε hr z (kernel_annihilates_rows Q z hz)
  obtain ⟨liftX, hlX⟩ := exists_clusterSeparatedParity Q SZ hQ hC hε hr x (kernel_annihilates_rows P x hx)
  let phaseZ (s : Syn) := wordPairing z (liftZ (s ∘ Sum.inl))
  let phaseX (s : Syn) := wordPairing x (liftX (s ∘ Sum.inr))
  let AZ := syndromeDressedPauli P Q horth (cssZCheck z) phaseZ
  let AX := syndromeDressedPauli P Q horth (cssXCheck x) phaseX
  have hnormZ : stabilizerSyndrome checks (cssZCheck z) = 0 := by
    rw [binaryCSSSyndrome_pureZ P Q horth, hz]
    funext a
    cases a <;> rfl
  have hnormX : stabilizerSyndrome checks (cssXCheck x) = 0 := by
    rw [binaryCSSSyndrome_pureX P Q horth, hx]
    funext a
    cases a <;> rfl
  have hnoncomm : ¬ PauliSymplectic.Commutes (cssZCheck z) (cssXCheck x) := by
    have hZX : wordPairing z x ≠ 0 := by
      rw [wordPairing_apply, dotProduct_comm, ← wordPairing_apply, hpair]
      exact one_ne_zero
    simpa [PauliSymplectic.Commutes, cssZCheck, cssXCheck, symplecticForm, wordPairing_apply, dotProduct] using hZX
  have heZ (w : Bits I) : AZ (bZ w) = binaryPhaseScalar (wordPairing z (w + liftZ (P w))) • bZ w := by
    let v : Reg := bZ w
    have hs := cssSyndromeSign_apply_of_selected_rows P Q horth Sum.inl (P w)
      (fun s => wordPairing z (liftZ s)) v (by
        intro j
        change toQubitOperator (cssZCheck (parityCheckRow P j)) v = binaryPhaseScalar (P w j) • v
        rw [← parityCheckRow_wordPairing P j w]
        with_unfolding_all exact cssZCheck_apply_basis (parityCheckRow P j) w)
    have hbare : toHermitianQubitOperator (cssZCheck z) v = binaryPhaseScalar (wordPairing z w) • v := by
      rw [hermitian_cssZ]
      with_unfolding_all exact cssZCheck_apply_basis z w
    change (toHermitianQubitOperator (cssZCheck z) * cssSyndromeSign P Q horth phaseZ) v =
      binaryPhaseScalar (wordPairing z (w + liftZ (P w))) • v
    rw [Module.End.mul_apply, show cssSyndromeSign P Q horth phaseZ v =
      binaryPhaseScalar (wordPairing z (liftZ (P w))) • v from hs, map_smul,
      hbare, smul_smul, binaryPairing_add_right,
      binaryPhaseScalar_add, mul_comm]
  have heX (w : Bits I) : AX (bX w) = binaryPhaseScalar (wordPairing x (w + liftX (Q w))) • bX w := by
    have hs := cssSyndromeSign_apply_of_selected_rows P Q horth Sum.inr (Q w)
      (fun s => wordPairing x (liftX s)) (bX w) (by
        intro j
        simpa only [binaryCSSParityCheckGenerators, parityCheckRow_wordPairing] using cssXCheck_apply_binaryFourierBasis (parityCheckRow Q j) w)
    change (toHermitianQubitOperator (cssXCheck x) * cssSyndromeSign P Q horth phaseX) (bX w) = _
    rw [Module.End.mul_apply, show cssSyndromeSign P Q horth phaseX (bX w) =
      binaryPhaseScalar (wordPairing x (liftX (Q w))) • bX w from hs, map_smul,
      hermitian_cssX, cssXCheck_apply_binaryFourierBasis, smul_smul,
      binaryPairing_add_right, binaryPhaseScalar_add, mul_comm]
  have hspread := abs_expectation_le_of_anticommute ρ AZ AX
    (syndromeDressedPauli_adjoint P Q horth _ hnormZ phaseZ)
    (syndromeDressedPauli_adjoint P Q horth _ hnormX phaseX)
    (syndromeDressedPauli_square P Q horth _ hnormZ phaseZ)
    (syndromeDressedPauli_square P Q horth _ hnormX phaseX)
    (syndromeDressedPauli_anticommute P Q horth _ _ hnormZ hnormX hnoncomm phaseZ phaseX)
  have events {κ : Type} [Fintype κ] (M : Bits I →ₗ[Bit] Bits κ)
      (b : OrthonormalBasis (Bits I) ℂ Reg) (A : Operator Reg) (a : Bits I) (lift : Bits κ → Bits I)
      (hpairing : ∀ w, A (b w) = binaryPhaseScalar (wordPairing a (w + lift (M w))) • b w)
      (hsep : ∀ u v, (HammingWeight (M u) : ℝ) ≤ ε → (HammingWeight (M v) : ℝ) ≤ ε →
        wordPairing a (u + lift (M u)) ≠ wordPairing a (v + lift (M v)) →
        radius < (HammingWeight (u + v) : ℝ))
      (hmean : |realExpectation ρ A| ≤ 3 / 4)
      (hbad : (∑ w ∈ Finset.univ.filter (fun w : Bits I => ε < HammingWeight (M w)), basisBornProbability b ρ w) ≤ 1 / 16) :
      hasSeparatedBornEvents (basisBornProbability b ρ) radius := by
    let good (w : Bits I) := (HammingWeight (M w) : ℝ) ≤ ε
    let pos (w : Bits I) := wordPairing a (w + lift (M w)) = 0
    have h := basisBornProbability_two_signs b ρ A pos good
      (by intro w; exact hpairing w) hmean (by simpa only [good, not_le] using hbad)
    refine ⟨Finset.univ.filter (fun w => good w ∧ pos w), Finset.univ.filter (fun w => good w ∧ ¬pos w),
      h.1, h.2, fun u hu v hv => ?_⟩
    obtain ⟨_, hgu, hpu⟩ := Finset.mem_filter.mp hu
    obtain ⟨_, hgv, hpv⟩ := Finset.mem_filter.mp hv
    refine hsep u v hgu hgv (fun he => hpv ?_)
    exact he.symm.trans hpu
  rcases hspread with h | h
  · exact Or.inl (events P bZ AZ z liftZ heZ hlZ h hZ)
  · exact Or.inr (events Q bX AX x liftX heX hlX h hX)

end

end QLDPCEncoding
