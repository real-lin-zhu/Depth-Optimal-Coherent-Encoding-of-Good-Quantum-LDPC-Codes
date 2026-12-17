import QLDPCEncoding.NativeLowEnergyDepth

/-!
# A uniform logarithmic depth lower bound at low temperature
-/

namespace QLDPCEncoding

open QEC.Coding QEC.Coding.CSSGibbs QEC.Coding.PauliSymplectic QEC.Semantics Tanner

noncomputable section

variable {A C E F G : Type} [Group G] [Nonempty A]
  [Fintype A] [Fintype C] [Fintype E] [Fintype F] [Fintype G]
  [DecidableEq A] [DecidableEq C] [DecidableEq E] [DecidableEq F] [DecidableEq G]
  (L R : PairedLabels A G) (H J : Matrix C A Bit)
  (KA : Module.Basis E Bit (LinearMap.ker H.mulVecLin)) (KB : Module.Basis F Bit (LinearMap.ker J.mulVecLin))

local notation "ZChecks" => nativeZChecks L R H J KA
local notation "XChecks" => nativeXChecks L R H J KB
local notation "ZLabels" => Bool × Face E C G
local notation "XLabels" => Bool × Face C F G

/-- All controlled preparation circuits of bounded arity for an approximate
physical Gibbs state have a logarithmic depth lower bound. -/
def HasNativeColdGibbsDepthLowerBound (β η : ℝ) : Prop :=
  ∃ (hZ : Function.Surjective ZChecks) (hX : Function.Surjective XChecks),
    ∀ (I : Type) [Fintype I] [DecidableEq I] (S : FiniteSubsystem I)
      (e : S.SelectedCoordinates ≃ Face A A G) (ρ : DensityOperator (Qubit.QubitRegister I)),
      IsIndependentQubitInput ρ → ∀ (arity : ℕ), 2 ≤ arity → ∀ layers : List (BoundedArityQubitLayer I arity),
        let n := Fintype.card (Face A A G)
        let P := reindexCSSCheck e ZChecks
        let Q := reindexCSSCheck e XChecks
        let horth := reindexCSSChecks_orthogonal e ZChecks XChecks (nativeChecks_orthogonal L R H J KA KB)
        physicalTraceDistance ((boundedArityCircuitOutputChannel layers S).mapDensity ρ) (
          nativeGibbs P Q horth (reindexCSSCheck_surjective e ZChecks hZ) (reindexCSSCheck_surjective e XChecks hX)
            (checkSectorGap n) β) ≤ η →
          Real.log n / (6 * Real.log arity) ≤ layers.length

set_option synthInstance.maxSize 16384 in
set_option maxHeartbeats 1200000 in
omit [DecidableEq A] in
theorem nativeColdGibbsDepthLowerBound {rho lam : ℝ}
    (hD : HasNativePreparationDepthLowerBounds L R H J KA KB rho lam)
    (ha : 0 < nativeRelativeSoundnessRadius rho (Fintype.card A) lam)
    (hLarge : (64 / (nativeRelativeSoundnessRadius rho (Fintype.card A) lam) ^ 2) ^ 2 ≤
      (Fintype.card (Face A A G) : ℝ))
    (β η : ℝ)
    (hc : ∀ n mZ mX : ℝ, 0 < mZ → mZ ≤ n → 0 < mX → mX ≤ n →
      (violationProbability (β * n / (2 * mZ)) + violationProbability (β * n / (2 * mX))) / 2 + η <
        nativeNormalizedEnergyThreshold rho (Fintype.card A) lam) :
    HasNativeColdGibbsDepthLowerBound L R H J KA KB β η := by
  obtain ⟨hZ, hX, hZpos, hZn, hXpos, hXn, hD⟩ := hD
  refine ⟨hZ, hX, fun I _ _ S e ρ hp arity hArity layers hTrace => ?_⟩
  let n := Fintype.card (Face A A G)
  have hCondition := hc n (Fintype.card ZLabels) (Fintype.card XLabels)
    (by exact_mod_cast hZpos) (by exact_mod_cast hZn)
    (by exact_mod_cast hXpos) (by exact_mod_cast hXn)
  have hDepth := (hD I S e ρ hp arity (by omega) layers).2 β η hCondition hTrace
  exact (nativePreparationDepth_logarithmic ha n arity layers.length Fintype.card_pos hArity hLarge hDepth).2

end

end QLDPCEncoding
