import QLDPCEncoding.NativeCheckDegree
import QLDPCEncoding.NativeLogarithmicEncoding
import QLDPCEncoding.NativeTannerDistance
import QLDPCEncoding.UniformNativeLocalFamily

/-!
# Good native codes with logarithmic on-block encoders

The rate, distance, LDPC bounds, and the exact resource-bounded
encoder are for the same native tensor checks. In the family theorem
their local constants are independent of the seed size.
-/

namespace QLDPCEncoding

open QEC.Coding QEC.Coding.PauliSymplectic QEC.Coding.StabilizerCode

noncomputable section

section SingleBlock

variable {A C E F G : Type} [Group G] [Fintype G] [DecidableEq G] [Fintype A]
  [Fintype C] [Fintype E] [Fintype F] [DecidableEq A] [DecidableEq C]

/-- Rate, distance, sparsity and exact encoding of one literal native block. -/
def HasGoodLogarithmicNativeCode (L R : PairedLabels A G) (H J : Matrix C A Bit)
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
    (∀ p, HammingWeight (fun i => parityCheckRow X i p) + HammingWeight (fun i => parityCheckRow Z i p) ≤ 4 * degree ^ 2) ∧
    (∃ d : ℕ, SemanticStabilizerDistance
      (binaryCSSSourceValidStabilizerOfParityChecks Z X (nativeChecks_orthogonal L R H J KA KB)) d ∧
        distance * (n : ℝ) ≤ (d : ℝ)) ∧
    HasLogarithmicNativeEncoder L R H J KA KB

set_option maxHeartbeats 800000 in
/-- The rate, distance, check bounds, and encoder follow together from
the same ranks, product expansion and elementary-kernel period. -/
theorem good_logarithmic_nativeCode (L R : PairedLabels A G) (H J : Matrix C A Bit)
    (KA : Module.Basis E Bit (LinearMap.ker H.mulVecLin))
    (KB : Module.Basis F Bit (LinearMap.ker J.mulVecLin)) (hG : IsPGroup 2 G)
    (K : Subgroup G) (hK : ∀ e : K, e ^ 2 = 1) (hIndex : Nat.card (G ⧸ K) ≤ Nat.log 2 (Nat.card G))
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
      HasGoodLogarithmicNativeCode L R H J KA KB rate (relativeDistanceBound rho (Fintype.card A) lam) := by
  classical
  have hDeg : 0 < Fintype.card A := (Nat.zero_le _).trans_lt hdim
  let : Nonempty A := Fintype.card_pos_iff.mp hDeg
  obtain ⟨hPos, d, hDist, hDistRatio⟩ := Tanner.native_compatibility_distance L R H J KA KB hG rfl hdim hdim
    hH hJ hRho hLam hGap hLeft hRight hExpand hExpandDual
  have hnPos : 0 < (Fintype.card (Face A A G) : ℝ) := by exact_mod_cast Fintype.card_pos
  have hDR := (le_div_iff₀ hnPos).mp hDistRatio
  have hEncoder := exists_logarithmic_nativeEncoder L R H J KA KB hG K hK hIndex hH hJ
  refine ⟨hPos, ?_⟩
  unfold HasGoodLogarithmicNativeCode
  refine ⟨?_, ?_, ?_, ?_, ⟨d, hDist, hDR⟩, hEncoder⟩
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
  · intro p
    have he : Fintype.card E ≤ Fintype.card A := by
      rw [← Module.finrank_eq_card_basis KA]
      exact (Submodule.finrank_le _).trans_eq (by simp)
    have hf : Fintype.card F ≤ Fintype.card A := by
      rw [← Module.finrank_eq_card_basis KB]
      exact (Submodule.finrank_le _).trans_eq (by simp)
    have hc : Fintype.card C ≤ Fintype.card A := by omega
    have hX := (nativeXChecks_degree_le L R H J KB p).trans
      (Nat.mul_le_mul (Nat.mul_le_mul_left 2 hc) hf)
    have hZ := (nativeZChecks_degree_le L R H J KA p).trans
      (Nat.mul_le_mul (Nat.mul_le_mul_left 2 he) hc)
    exact (Nat.add_le_add hX hZ).trans_eq (by ring)

end SingleBlock

variable {I : Type} [Fintype I] [Nonempty I]
  (H : ℕ → Type) [∀ t, Group (H t)] [∀ t, Fintype (H t)]

/-- Native codes at a fixed rate target, with fixed local choices and
block size at least the corresponding seed size. -/
def HasGoodLogarithmicNativeFamily (s : ∀ t, I → H t) (rate : ℝ) : Prop :=
    ∃ (k₀ : ℕ) (P : Bits (AmplifiedSeedLabel I k₀) →ₗ[Bit] Bits (AmplifiedSeedCheck I k₀)) (k₁ m r : ℕ),
      let B := ExtensionPairIndex I k₀ k₁ m
      let A := Bool × B
      let _ : DecidableEq A := Classical.decEq _
      ∃ (F J : Matrix (Fin r) A Bit) (distance : ℝ), 0 < distance ∧ ∀ t : ℕ,
        let s₀ := (pairedPowerLabels (s t) k₀ 95).generator
        let G := CayleyEdgeExtension s₀ P
        let _ : Fintype G := cayleyEdgeExtensionFintype s₀ P
        let _ : DecidableEq G := Classical.decEq _
        let L := pairedPowerLabels (cayleyExtensionLazyGenerator s₀ P) k₁ m
        Fintype.card (H t) ≤ Fintype.card (Face A A G) ∧
          HasGoodLogarithmicNativeCode L L F J (Module.finBasis Bit F.mulVecLin.ker)
            (Module.finBasis Bit J.mulVecLin.ker) rate distance

set_option maxHeartbeats 800000 in
/-- Uniformly expanding finite two-group seeds give good native blocks
of at least the seed sizes, with one set of local data and resource constants. -/
theorem exists_good_logarithmic_nativeFamily_of_seeds
    (s : ∀ t, I → H t) (inv : Equiv.Perm I)
    (hinv : ∀ t i, s t (inv i) = (s t i)⁻¹) (hG : ∀ t, IsPGroup 2 (H t))
    {seedNorm : ℝ} (hseed0 : 0 ≤ seedNorm) (hseed1 : seedNorm < 1)
    (hseed : ∀ t, WalkNormBound (fun i => Equiv.mulRight (s t i)) seedNorm)
    (rate : ℝ) (hRate0 : 0 < rate) (hRate1 : rate < 1) : HasGoodLogarithmicNativeFamily H s rate := by
  classical
  unfold HasGoodLogarithmicNativeFamily
  obtain ⟨k₀, P, k₁, m, r, F, J, rho, lam, _, hdim, hRate, hRho, hLam, hGap, _, hExp, hFam⟩ :=
    exists_uniform_nativeLocalFamily_of_seeds H s inv hinv hG hseed0 hseed1 hseed rate hRate0 hRate1
  let A := Bool × ExtensionPairIndex I k₀ k₁ m
  let : DecidableEq A := Classical.decEq _
  let distance := relativeDistanceBound rho (Fintype.card A) lam
  have hGood (t : ℕ) :
      let s₀ := (pairedPowerLabels (s t) k₀ 95).generator
      let G := CayleyEdgeExtension s₀ P
      let _ : Fintype G := cayleyEdgeExtensionFintype s₀ P
      let _ : DecidableEq G := Classical.decEq _
      let L := pairedPowerLabels (cayleyExtensionLazyGenerator s₀ P) k₁ m
      0 < distance ∧ Fintype.card (H t) ≤ Fintype.card (Face A A G) ∧
        HasGoodLogarithmicNativeCode L L F J (Module.finBasis Bit F.mulVecLin.ker)
          (Module.finBasis Bit J.mulVecLin.ker) rate distance := by
    let s₀ := (pairedPowerLabels (s t) k₀ 95).generator
    let G := CayleyEdgeExtension s₀ P
    let : Fintype G := cayleyEdgeExtensionFintype s₀ P
    let : DecidableEq G := Classical.decEq _
    let L := pairedPowerLabels (cayleyExtensionLazyGenerator s₀ P) k₁ m
    let E := cayleyEdgeKernel s₀ P
    obtain ⟨hE, h2, hSize, hLog, hF, hJ, hRight, hLeft⟩ := hFam t
    have hb : 2 * Fintype.card (Fin r) < Fintype.card A := by simpa only [Fintype.card_fin] using hdim
    have hr : rate ≤ (1 - 2 * (Fintype.card (Fin r) : ℝ) / Fintype.card A) ^ 2 := by
      simpa only [Fintype.card_fin] using hRate
    have h := good_logarithmic_nativeCode L L F J (Module.finBasis Bit F.mulVecLin.ker)
      (Module.finBasis Bit J.mulVecLin.ker) h2 E hE hLog hF hJ hb hr hRho hLam hGap hLeft hRight hExp.1 hExp.2
    have hg : Fintype.card G ≤ Fintype.card (Face A A G) := by
      simp only [Fintype.card_prod, ← Nat.mul_assoc]
      have ha : 0 < Fintype.card A := (Nat.zero_le _).trans_lt hdim
      exact Nat.le_mul_of_pos_left _ (Nat.mul_pos ha ha)
    exact ⟨h.1, hSize.trans (Nat.card_eq_fintype_card.le.trans hg), h.2⟩
  exact ⟨k₀, P, k₁, m, r, F, J, distance, (hGood 0).1, fun t => (hGood t).2⟩

end

end QLDPCEncoding
