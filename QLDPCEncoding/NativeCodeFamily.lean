import QLDPCEncoding.IndexedInverses
import QLDPCEncoding.StageGibbs
import QLDPCEncoding.CheckStreams
import QLDPCEncoding.NativeParameters
import QLDPCEncoding.NativeEnergyGap
import QLDPCEncoding.NativeRecoveryResources
import QLDPCEncoding.NativeColdGibbsDepth

/-!
# Native codes, joint recovery and low-temperature lower bounds
-/

namespace QLDPCEncoding

open QEC.Coding QEC.Coding.CSSGibbs QEC.Coding.PauliSymplectic QEC.Semantics Tanner

noncomputable section

set_option synthInstance.maxSize 16384
set_option synthInstance.maxHeartbeats 200000

section SingleBlock

variable {A C E F G : Type} [Group G] [Nonempty A]
  [Fintype A] [Fintype C] [Fintype E] [Fintype F] [Fintype G]
  [DecidableEq A] [DecidableEq C] [DecidableEq E] [DecidableEq F] [DecidableEq G]
  (L R : PairedLabels A G) (H J : Matrix C A Bit)
  (KA : Module.Basis E Bit (LinearMap.ker H.mulVecLin)) (KB : Module.Basis F Bit (LinearMap.ker J.mulVecLin))

/-- Proposition 3, counting the two check sectors separately. -/
theorem nativeCombinedDegree (N : NativeNormalization L R H J) (p : Face A A G) :
    HammingWeight (fun i => parityCheckRow (nativeXChecks L R H J KB) i p) +
    HammingWeight (fun i => parityCheckRow (nativeZChecks L R H J KA) i p) ≤
      4 * Fintype.card C * (Fintype.card A - Fintype.card C) := by
  have hx := N.nativeXChecks_card KB
  have hz := N.nativeZChecks_card KA
  simp only [Fintype.card_prod, Fintype.card_bool, ← mul_assoc] at hx hz
  have hx' := Nat.eq_of_mul_eq_mul_right (Fintype.card_pos (α := G)) hx
  have hz' := Nat.eq_of_mul_eq_mul_right (Fintype.card_pos (α := G)) hz
  refine (Nat.add_le_add (nativeXChecks_degree_le L R H J KB p)
    (nativeZChecks_degree_le L R H J KA p)).trans ?_
  rw [hx', hz']
  exact le_of_eq (by ring)

end SingleBlock

section Family
open FastLine Filter

variable {I : Type} [Fintype I] [Nonempty I]
  (H : ℕ → Type) [∀ t, _root_.Group (H t)] [seedFintype : ∀ t, Fintype (H t)]

/-- A single vanishing exponent for the encoder and Gibbs schedule on
each block, together with the estimates at every fixed positive slack. -/
def ScheduleBounds (B : ℕ → ℝ → Prop) : Prop :=
  (∀ ε : ℝ, 0 < ε → ∀ᶠ t in atTop, B t ε) ∧
    ∃ e : ℕ → ℝ, Tendsto e atTop (nhds 0) ∧ (∀ t, 0 < e t) ∧ ∀ᶠ t in atTop, B t (e t)

theorem scheduleBounds {B : ℕ → ℝ → Prop}
    (h : ∀ ε : ℝ, 0 < ε → ∀ᶠ t in atTop, B t ε) : ScheduleBounds B := by
  classical
  let u : ℕ → ℝ := fun j => 1/((j:ℝ)+1)
  have hu (j : ℕ) : 0 < u j := by unfold u; positivity
  let p := fun t j : ℕ => B t (u j)
  let k := fun t => Nat.findGreatest (p t) t
  have hk : Tendsto k atTop atTop := by
    refine tendsto_atTop.2 fun j => ?_
    filter_upwards [eventually_ge_atTop j,h (u j) (hu j)] with t ht hb
    exact Nat.le_findGreatest ht (show p t j from hb)
  refine ⟨h,u ∘ k,tendsto_one_div_add_atTop_nhds_zero_nat.comp hk,fun t => hu _,?_⟩
  filter_upwards [h (u 0) (hu 0)] with t ht
  exact Nat.findGreatest_spec (Nat.zero_le t) (show p t 0 from ht)

/-- Code parameters, recovery and preparation lower bounds on the same blocks. -/
def HasNativeCodeFamily (s : ∀ t, I → H t) (rate : ℝ) (height : ℕ) : Prop :=
  ∃ (k₀ : ℕ) (P : Bits (AmplifiedSeedLabel I k₀) →ₗ[Bit] Bits (AmplifiedSeedCheck I k₀)) (k₁ m r : ℕ),
    let A := Bool × ExtensionPairIndex I k₀ k₁ m
    let _ : DecidableEq A := Classical.decEq _
    ∃ (F J : Matrix (Fin r) A Bit) (distance rho lam : ℝ) (seq size depth : ℕ),
      (let v := fun t => (pairedPowerLabels (s t) k₀ 95).generator
       let _ : ∀ t, Fintype (CayleyEdgeExtension (v t) P) :=
         fun t => cayleyEdgeExtensionFintype (v t) P
       AddressLevel.Streamed (Y := fun t => CayleyEdgeExtension (v t) P) F J
         (Module.finBasis Bit F.mulVecLin.ker) (Module.finBasis Bit J.mulVecLin.ker)
         (fun t => pairedPowerLabels (cayleyExtensionLazyGenerator (v t) P) k₁ m)
         (height+1) ∧
       AddressLevel.IndexedInverses (Y := fun t => CayleyEdgeExtension (v t) P) F J
         (Module.finBasis Bit F.mulVecLin.ker) (Module.finBasis Bit J.mulVecLin.ker)
         (fun t => pairedPowerLabels (cayleyExtensionLazyGenerator (v t) P) k₁ m)
         (height+1)) ∧
      ScheduleBounds (fun t ε =>
        let s₀ := (pairedPowerLabels (s t) k₀ 95).generator
        let G := CayleyEdgeExtension s₀ P
        let _ : Fintype G := cayleyEdgeExtensionFintype s₀ P
        let _ : DecidableEq G := Classical.decEq _
        let L := pairedPowerLabels (cayleyExtensionLazyGenerator s₀ P) k₁ m
        let KA := Module.finBasis Bit F.mulVecLin.ker
        let KB := Module.finBasis Bit J.mulVecLin.ker
        let N := Fintype.card (Face A A G)
        ∃ (U : SystematicNativePivot L F) (V : SystematicNativePivot L.reverseTranslations J),
          EncodesWithin U V KA KB (N * Real.log N ^ ((1/2:ℝ)+ε))
            (4*encoderConstant (Fintype.card (Fin r)) (Fintype.card A) height * Real.log N) ∧
          GibbsWithin U V KA KB (thermalBudget N ε)
            (thermalConstant (Fintype.card (Fin r)) (Fintype.card A) height
              (Module.finrank Bit F.mulVecLin.ker) (Module.finrank Bit J.mulVecLin.ker) * Real.log N)) ∧
      0 < distance ∧ 0 < jointRecoveryRadius rho (Fintype.card A) lam ∧
        0 < nativeRelativeSoundnessRadius rho (Fintype.card A) lam ∧
        0 < nativeNormalizedEnergyThreshold rho (Fintype.card A) lam ∧
        ∃ β₀ η : ℝ, 0 < β₀ ∧ 0 < η ∧ ∀ t : ℕ,
        let s₀ := (pairedPowerLabels (s t) k₀ 95).generator
        let G := CayleyEdgeExtension s₀ P
        let _ : Fintype G := cayleyEdgeExtensionFintype s₀ P
        let _ : DecidableEq G := Classical.decEq _
        let L := pairedPowerLabels (cayleyExtensionLazyGenerator s₀ P) k₁ m
        let KA := Module.finBasis Bit F.mulVecLin.ker
        let KB := Module.finBasis Bit J.mulVecLin.ker
        @Fintype.card (H t) (seedFintype t) ≤ Fintype.card (Face A A G) ∧
          NativeParameters L L F J KA KB rate distance ∧ IndependentNativeChecks L L F J KA KB ∧
          HasNativeJointRecovery F J KA KB L rho lam seq size depth ∧
          HasNativePreparationDepthLowerBounds L L F J KA KB rho lam ∧
          (∀ p, HammingWeight (fun i => parityCheckRow (nativeXChecks L L F J KB) i p) +
            HammingWeight (fun i => parityCheckRow (nativeZChecks L L F J KA) i p) ≤
              4 * r * (Fintype.card A - r)) ∧
          ((64 / (nativeRelativeSoundnessRadius rho (Fintype.card A) lam) ^ 2) ^ 2 ≤
            (Fintype.card (Face A A G) : ℝ) → ∀ β ≥ β₀,
            HasNativeColdGibbsDepthLowerBound L L F J KA KB β η)

set_option maxHeartbeats 5000000 in
theorem exists_nativeCodeFamily_of_seeds
    (s : ∀ t, I → H t) (inv : Equiv.Perm I)
    (hinv : ∀ t i, s t (inv i) = (s t i)⁻¹) (hG : ∀ t, IsPGroup 2 (H t))
    {seedNorm : ℝ} (hseed0 : 0 ≤ seedNorm) (hseed1 : seedNorm < 1)
    (hseed : ∀ t, WalkNormBound (fun i => Equiv.mulRight (s t i)) seedNorm)
    (height : ℕ) (generated : AddressLevel.Generated (H := H) s height)
    (growth : Tendsto (fun t => Fintype.card (H t)) atTop atTop)
    (ready : ∀ r : ℕ, 0 < r → ∀ d : ℕ, ∀ᶠ t in atTop, Ready (Fin r) d height (H t))
    (rate : ℝ) (hRate0 : 0 < rate) (hRate1 : rate < 1) : HasNativeCodeFamily H s rate height := by
  classical
  obtain ⟨k₀, P, k₁, m, r, F, J, rho, lam, hdegree, hRows, hdim, hRate, hRho, hLam, hGap, hGamma, hExp, hFam⟩ :=
    exists_uniform_nativeLocalFamily_of_seeds H s inv hinv hG hseed0 hseed1 hseed (workFactor 80 height + 4) rate hRate0 hRate1
  let A := Bool × ExtensionPairIndex I k₀ k₁ m
  let : DecidableEq A := Classical.decEq _
  let KA := Module.finBasis Bit F.mulVecLin.ker
  let KB := Module.finBasis Bit J.mulVecLin.ker
  have enc : ∀ ε : ℝ, 0 < ε → ∀ᶠ t : ℕ in Filter.atTop,
        let s₀ := (pairedPowerLabels (s t) k₀ 95).generator
        let G := CayleyEdgeExtension s₀ P
        let _ : Fintype G := cayleyEdgeExtensionFintype s₀ P
        let _ : DecidableEq G := Classical.decEq _
        let L := pairedPowerLabels (cayleyExtensionLazyGenerator s₀ P) k₁ m
        let N := Fintype.card (Face A A G)
        ∃ (U : SystematicNativePivot L F) (V : SystematicNativePivot L.reverseTranslations J),
          EncodesWithin U V KA KB (N * Real.log N ^ ((1/2:ℝ)+ε))
            (4*encoderConstant (Fintype.card (Fin r)) (Fintype.card A) height * Real.log N) ∧
          GibbsWithin U V KA KB (thermalBudget N ε)
            (thermalConstant (Fintype.card (Fin r)) (Fintype.card A) height
              (Module.finrank Bit F.mulVecLin.ker) (Module.finrank Bit J.mulVecLin.ker) * Real.log N) := by
    intro ε hε
    let c := encoderConstant (Fintype.card (Fin r)) (Fintype.card A) height
    let w := writerConstant (Fintype.card (Fin r)) (Fintype.card A) height
      (Fintype.card (Fin (Module.finrank Bit F.mulVecLin.ker)))
      (Fintype.card (Fin (Module.finrank Bit J.mulVecLin.ker)))
    obtain ⟨B,hB⟩ := Filter.eventually_atTop.1 ((gateScale c ε hε).and
      ((gateScale c (ε/2) (half_pos hε)).and
        (thermalScale (Fintype.card A*Fintype.card A+5+w) ε hε)))
    filter_upwards [ready r hRows (r*r*Fintype.card A), growth.eventually_ge_atTop B] with t ht hb
    intro s₀ G fG dG L N
    obtain ⟨two,h2,hSize,hlog,hF,hJ,_⟩ := hFam t
    obtain ⟨U⟩ := exists_systematicNativePivot h2 L F hF
    obtain ⟨V⟩ := exists_systematicNativePivot h2 L.reverseTranslations J hJ
    have hN : B ≤ N := by
      apply (hb.trans hSize).trans
      rw [Nat.card_eq_fintype_card]
      unfold N
      simp only [Face,Fintype.card_prod,← Nat.mul_assoc]
      exact Nat.le_mul_of_pos_left _ (Nat.mul_pos Fintype.card_pos Fintype.card_pos)
    let e := cayleyEdgeExtension_quotient s₀ P
    have hg : Fintype.card (H t) ≤ Nat.log 2 (Fintype.card G) := by
      rw [Nat.card_congr e.toEquiv,Nat.card_eq_fintype_card,Nat.card_eq_fintype_card] at hlog
      exact hlog
    have hstage := ht G (cayleyEdgeKernel s₀ P) two e hg
    have hroom : 1+workFactor 80 height+2 ≤ 2*(Fintype.card A-1) := by
      change workFactor 80 height + 4 ≤ Fintype.card A at hdegree
      omega
    have hdim' : 2*Fintype.card (Fin r) ≤ Fintype.card A := by rw [Fintype.card_fin]; exact hdim.le
    have hst : Stage (Fin r) (Fintype.card (Fin r)*Fintype.card (Fin r)*Fintype.card A) height G := by
      rw [Fintype.card_fin]; exact hstage
    obtain ⟨h₁,h₂,h₃⟩ := hB N hN
    have enc' := stageEncoder U V KA KB height hdim' hroom hst (ε/2) h₂
    have gibbs := stageGibbs U V KA KB height hdim' hroom hst ε h₃ enc'
    refine ⟨U,V,stageEncoder U V KA KB height hdim' hroom hst ε h₁,?_⟩
    simpa only [Fintype.card_fin] using gibbs
  let distance := relativeDistanceBound rho (Fintype.card A) lam
  have hDegree : (0 : ℝ) < Fintype.card A := by exact_mod_cast Fintype.card_pos
  have hTau := jointRecoveryRadius_pos hRho hDegree hGamma
  have hMargin : 0 < spectralMargin rho lam := by
    unfold spectralMargin
    rw [mul_comm]
    exact sub_pos.mpr ((lt_div_iff₀ (by positivity : 0 < rho + 4)).mp hGap)
  obtain ⟨hSound, _, hEnergy⟩ := nativeSoundness_scales_positive hRho hDegree hMargin
  have hDistance : 0 < distance := by
    change 0 < relativeDistanceBound rho (Fintype.card A) lam
    unfold relativeDistanceBound quadraticCoefficient
    positivity
  obtain ⟨seq, size, depth, hRecovery⟩ := exists_uniform_nativeJointRecovery F J KA KB hRho hLam hGamma hExp.1 hExp.2
  let ε := nativeNormalizedEnergyThreshold rho (Fintype.card A) lam
  obtain ⟨b, hbpos, hc⟩ := exists_nativeThermalThreshold ε (ε / 2) (half_lt_self hEnergy)
  refine ⟨k₀, P, k₁, m, r, F, J, distance, rho, lam, seq, size, depth,
    ?_, scheduleBounds enc, hDistance, hTau, hSound, hEnergy,
    b + 1, ε / 2, by linarith, half_pos hEnergy, fun t => ?_⟩
  · let v := fun t => (pairedPowerLabels (s t) k₀ 95).generator
    let _ : ∀ t, Fintype (CayleyEdgeExtension (v t) P) :=
      fun t => cayleyEdgeExtensionFintype (v t) P
    let labels := fun t => pairedPowerLabels (cayleyExtensionLazyGenerator (v t) P) k₁ m
    have hg := generated.next k₀ k₁ m P
    refine ⟨?_,?_⟩
    · apply AddressLevel.Listed.streamed
      exact AddressLevel.Generated.listed (Y := fun t => CayleyEdgeExtension (v t) P)
        F J KA KB labels hg (fun _ => rfl)
    · obtain ⟨_,_,_,_,hF,hJ,_⟩ := hFam 0
      exact AddressLevel.Generated.indexed (Y := fun t => CayleyEdgeExtension (v t) P)
        F J KA KB labels hg (Nat.succ_pos _) hRows hdim.le
        (by simp only [Nat.add_sub_cancel]; omega) (fun _ => rfl)
        (fun t => (hFam t).2.1) hF hJ
  let s₀ := (pairedPowerLabels (s t) k₀ 95).generator
  let G := CayleyEdgeExtension s₀ P
  let : Fintype G := cayleyEdgeExtensionFintype s₀ P
  let : DecidableEq G := Classical.decEq _
  let L := pairedPowerLabels (cayleyExtensionLazyGenerator s₀ P) k₁ m
  obtain ⟨_, h2, hSize, _, hF, hJ, hRight, hLeft⟩ := hFam t
  have hb : 2 * Fintype.card (Fin r) < Fintype.card A := by simpa only [Fintype.card_fin] using hdim
  have hr : rate ≤ (1 - 2 * (Fintype.card (Fin r) : ℝ) / Fintype.card A) ^ 2 := by
    simpa only [Fintype.card_fin] using hRate
  have h := nativeParameters_of_expansion L L F J KA KB h2 hF hJ hb hr hRho hLam hGap hLeft hRight hExp.1 hExp.2
  obtain ⟨_, _, _, ⟨d, hd, _⟩⟩ := h.2
  have hg : Fintype.card G ≤ Fintype.card (Face A A G) := by
    simp only [Fintype.card_prod, ← Nat.mul_assoc]
    exact Nat.le_mul_of_pos_left _ (Nat.mul_pos Fintype.card_pos Fintype.card_pos)
  obtain ⟨N⟩ := exists_nativeNormalization L L F J h2 hF hJ
  have hD := native_preparationDepthLowerBounds L L F J KA KB h2 hF hJ (by simpa) hb hd hRho hLam hMargin
    hLeft hRight hExp.1 hExp.2
  refine ⟨hSize.trans (Nat.card_eq_fintype_card.le.trans hg), h.2, independentNativeChecks L L F J KA KB N, hRecovery L h2 hF hJ hLeft hRight,
    hD, ?_, ?_⟩
  · simpa only [Fintype.card_fin] using nativeCombinedDegree L L F J KA KB N
  · intro hLarge β hβ
    exact nativeColdGibbsDepthLowerBound L L F J KA KB hD hSound hLarge β (ε / 2)
      (hc β (by linarith))

end Family

end

end QLDPCEncoding
