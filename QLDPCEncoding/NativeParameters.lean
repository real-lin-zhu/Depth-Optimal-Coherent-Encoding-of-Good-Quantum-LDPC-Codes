import QLDPCEncoding.NativeCheckDegree
import QLDPCEncoding.NativeNormalization
import QLDPCEncoding.NativeTannerDistance
import QLDPCEncoding.UniformNativeLocalFamily

/-! Proposition 3. Rate, check weights and distance for the native checks. -/

namespace QLDPCEncoding

open QEC.Coding QEC.Coding.PauliSymplectic QEC.Coding.StabilizerCode

noncomputable section

section SingleBlock

variable {A C E F G : Type} [Group G] [Fintype G] [DecidableEq G] [Fintype A]
  [Fintype C] [Fintype E] [Fintype F] [DecidableEq A] [DecidableEq C]

/-- Rate, distance and check weights of one literal native block. -/
def NativeParameters (L R : PairedLabels A G) (H J : Matrix C A Bit)
    (KA : Module.Basis E Bit (LinearMap.ker H.mulVecLin))
    (KB : Module.Basis F Bit (LinearMap.ker J.mulVecLin)) (rate distance : ℝ) : Prop :=
  let n := Fintype.card (Face A A G)
  let degree := Fintype.card A
  let k : ℕ := (degree - 2 * Fintype.card C) ^ 2 * Fintype.card G
  let X := nativeXChecks L R H J KB
  let Z := nativeZChecks L R H J KA
  rate * (n : ℝ) ≤ (k : ℝ) ∧
    (∀ i, HammingWeight (parityCheckRow X i) ≤ degree ^ 2) ∧
    (∀ i, HammingWeight (parityCheckRow Z i) ≤ degree ^ 2) ∧
    (∃ d : ℕ, SemanticStabilizerDistance
      (binaryCSSSourceValidStabilizerOfParityChecks Z X (nativeChecks_orthogonal L R H J KA KB)) d ∧
        distance * (n : ℝ) ≤ (d : ℝ))

set_option maxHeartbeats 800000 in
theorem nativeParameters_of_expansion (L R : PairedLabels A G) (H J : Matrix C A Bit)
    (KA : Module.Basis E Bit (LinearMap.ker H.mulVecLin))
    (KB : Module.Basis F Bit (LinearMap.ker J.mulVecLin)) (hG : IsPGroup 2 G)
    (hH : Function.Surjective (augmentedEndpointStack L H).mulVec)
    (hJ : Function.Surjective (augmentedEndpointStack R J).mulVec)
    (hdim : 2 * Fintype.card C < Fintype.card A)
    {rate rho lam : ℝ} (hRate : rate ≤ (1 - 2 * (Fintype.card C : ℝ) / Fintype.card A) ^ 2)
    (hRho : 0 < rho) (hLam : 0 ≤ lam) (hGap : lam < rho ^ 2 / (rho + 4))
    (hLeft : WalkNormBound (Tanner.leftSteps L) lam) (hRight : WalkNormBound (Tanner.rightSteps R) lam)
    (hExpand : Tanner.HasProductExpansion (parityCheckRowCode H.mulVecLin) (parityCheckKernelCode J.mulVecLin)
      (rho * Fintype.card A))
    (hExpandDual : Tanner.HasProductExpansion (parityCheckKernelCode H.mulVecLin) (parityCheckRowCode J.mulVecLin)
      (rho * Fintype.card A)) :
    0 < relativeDistanceBound rho (Fintype.card A) lam ∧
      NativeParameters L R H J KA KB rate (relativeDistanceBound rho (Fintype.card A) lam) := by
  classical
  have hDeg : 0 < Fintype.card A := (Nat.zero_le _).trans_lt hdim
  let : Nonempty A := Fintype.card_pos_iff.mp hDeg
  obtain ⟨hPos, d, hDist, hDistRatio⟩ := Tanner.native_compatibility_distance L R H J KA KB hG rfl hdim hdim
    hH hJ hRho hLam hGap hLeft hRight hExpand hExpandDual
  have hnPos : 0 < (Fintype.card (Face A A G) : ℝ) := by exact_mod_cast Fintype.card_pos
  have hDR := (le_div_iff₀ hnPos).mp hDistRatio
  refine ⟨hPos, ?_⟩
  unfold NativeParameters
  refine ⟨?_, ?_, ?_, ⟨d, hDist, hDR⟩⟩
  · let n := Fintype.card (Face A A G)
    let degree := Fintype.card A
    let rows := Fintype.card C
    have hDegree : (degree : ℝ) ≠ 0 := by exact_mod_cast hDeg.ne'
    have hN : n = degree ^ 2 * Fintype.card G := by simp only [n, degree, Fintype.card_prod, pow_two, Nat.mul_assoc]
    have hSub : 2 * rows ≤ degree := hdim.le
    change rate * (n : ℝ) ≤ (((degree - 2 * rows) ^ 2 * Fintype.card G : ℕ) : ℝ)
    calc
      _ ≤ (1 - 2 * (rows : ℝ) / degree) ^ 2 * (n : ℝ) := mul_le_mul_of_nonneg_right hRate (by positivity)
      _ = _ := by
        simp only [hN, Nat.cast_mul, Nat.cast_pow, Nat.cast_sub hSub, Nat.cast_ofNat]
        field_simp [hDegree]
  · rintro ⟨h, c, f, g⟩
    rw [nativeXChecks_row]
    simpa only [pow_two] using cornerCheck_weight_le L R h h g (H c) (KB f).val
  · rintro ⟨h, e, c, g⟩
    rw [nativeZChecks_row]
    simpa only [pow_two] using cornerCheck_weight_le L R (!h) h g (KA e).val (J c)

end SingleBlock

end

end QLDPCEncoding
