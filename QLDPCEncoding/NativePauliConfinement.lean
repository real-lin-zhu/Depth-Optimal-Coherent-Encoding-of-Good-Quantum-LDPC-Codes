import QLDPCEncoding.NativeTannerSoundness
import QLDPCEncoding.PauliCosetEnergy
import QLDPCEncoding.PauliJumpDynamics

/-!
# Confinement and first exit for the native code

The two native small-error bounds yield the stated energy per reduced
Pauli site. The first-exit theorem then applies directly to the literal
check Hamiltonian on the physical stabilizer quotient.
-/

namespace QLDPCEncoding.Tanner

open QEC.Coding
open scoped NNReal

noncomputable section

variable {A B C D E F G : Type} [Group G] [Fintype G] [DecidableEq G]
  [Fintype A] [Fintype B] [Fintype C] [Fintype D] [Fintype E] [Fintype F]
  [DecidableEq A] [DecidableEq B] [Nonempty A] [Nonempty B]
  (L : PairedLabels A G) (R : PairedLabels B G) (H : Matrix C A Bit) (J : Matrix D B Bit)
  (KA : Module.Basis E Bit (LinearMap.ker H.mulVecLin))
  (KB : Module.Basis F Bit (LinearMap.ker J.mulVecLin))

local notation "Hz" => nativeZChecks L R H J KA
local notation "Hx" => nativeXChecks L R H J KB
local notation "SX" => LinearCode.carrier (parityCheckRowCode Hx)
local notation "SZ" => LinearCode.carrier (parityCheckRowCode Hz)
local notation "Ω" => CSSPauliCoset SX SZ
local notation "energy" => cssCosetEnergy Hz Hx (nativeChecks_orthogonal L R H J KA KB)
local notation "Σs" => (Bool × Face E D G) ⊕ (Bool × Face C F G)

def nativeConfinementRadius (Δ g : ℕ) (ρ lam : ℝ) : ℝ :=
  (ρ * spectralMargin ρ lam / (4 * Δ * quadraticCoefficient ρ Δ)) * ((Δ : ℝ) ^ 2 * g)

def nativeSoundnessConstant (Δ : ℕ) (ρ lam : ℝ) : ℝ :=
  (Δ : ℝ) ^ 2 * (1 + 2 * (4 * ρ + 8) / spectralMargin ρ lam)

theorem nativePauliCoset_confinement {ρ lam : ℝ} (hΔ : Fintype.card B = Fintype.card A)
    (hρ : 0 < ρ) (hlam : 0 ≤ lam) (hL : WalkNormBound (leftSteps L) lam) (hR : WalkNormBound (rightSteps R) lam)
    (hX : HasProductExpansion (parityCheckRowCode H.mulVecLin) (parityCheckKernelCode J.mulVecLin) (ρ * Fintype.card A))
    (hZ : HasProductExpansion (parityCheckKernelCode H.mulVecLin) (parityCheckRowCode J.mulVecLin) (ρ * Fintype.card A))
    (hγ : 0 < spectralMargin ρ lam) (gap : Σs → ℝ) (Jmin : ℝ) (hJ : 0 ≤ Jmin) (hg : ∀ a, Jmin ≤ gap a)
    (e : Ω) (he : (cssCosetWeight SX SZ e : ℝ) ≤ nativeConfinementRadius (Fintype.card A) (Fintype.card G) ρ lam) :
    (Jmin / nativeSoundnessConstant (Fintype.card A) ρ lam) * cssCosetWeight SX SZ e ≤ energy gap e := by
  have hp : 0 < nativeSoundnessConstant (Fintype.card A) ρ lam := by
    have hcard : (0 : ℝ) < Fintype.card A := by exact_mod_cast Fintype.card_pos
    unfold nativeSoundnessConstant
    positivity
  exact cssCosetEnergy_confinement Hz Hx (nativeChecks_orthogonal L R H J KA KB) gap Jmin _ _ hJ hg hp
    (fun x hx => nativeX_smallError_soundness L R H J KA KB x hΔ hρ hlam hL hR hX hγ hx)
    (fun z hz => nativeZ_smallError_soundness L R H J KA KB z hΔ hρ hlam hL hR hZ hγ hz) e he

theorem nativePauli_firstExit_bound {ρ lam : ℝ} (hΔ : Fintype.card B = Fintype.card A)
    (hρ : 0 < ρ) (hlam : 0 ≤ lam) (hL : WalkNormBound (leftSteps L) lam) (hR : WalkNormBound (rightSteps R) lam)
    (hX : HasProductExpansion (parityCheckRowCode H.mulVecLin) (parityCheckKernelCode J.mulVecLin) (ρ * Fintype.card A))
    (hZ : HasProductExpansion (parityCheckKernelCode H.mulVecLin) (parityCheckRowCode J.mulVecLin) (ρ * Fintype.card A))
    (hγ : 0 < spectralMargin ρ lam) (gap : Σs → ℝ) (Jmin : ℝ) (hJ : 0 ≤ Jmin) (hg : ∀ a, Jmin ≤ gap a)
    (rate : Ω → (Face A B G × NonidentityPauli) → ℝ≥0) (Γ : ℝ≥0) (hΓ : 0 < Γ) (hrate : ∀ e j, rate e j ≤ Γ)
    (β : ℝ) (hβ : 0 ≤ β) (r : ℕ) (hr : 0 < r) (hsmall : (r : ℝ) ≤ nativeConfinementRadius (Fintype.card A) (Fintype.card G) ρ lam)
    (hbal : ∀ e j, let f := applyPauliJump SX SZ e j
      Real.exp (-β * energy gap e) * rate e j = Real.exp (-β * energy gap f) * rate f j) (t : ℝ≥0) :
    let n := Fintype.card (Face A B G)
    let κ := Jmin / nativeSoundnessConstant (Fintype.card A) ρ lam
    pauliFirstExitProbability SX SZ rate Γ hΓ hrate r t ≤
      min 1 ((t : ℝ) * ((3 * n * (Γ : ℝ)) * (3 ^ r * n.choose r) * Real.exp (-β * κ * r))) := by
  refine pauli_firstExit_bound SX SZ rate Γ hΓ hrate (energy gap) β _ hβ r hr (cssCosetEnergy_zero _ _ _ _) ?_ hbal t
  intro e he
  have hw : (cssCosetWeight SX SZ e : ℝ) ≤ nativeConfinementRadius (Fintype.card A) (Fintype.card G) ρ lam := by
    exact (congrArg (fun k : ℕ => (k : ℝ)) he).le.trans hsmall
  have h := nativePauliCoset_confinement L R H J KA KB hΔ hρ hlam hL hR hX hZ hγ gap Jmin hJ hg e hw
  rwa [he] at h

end

end QLDPCEncoding.Tanner
