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

/-- All controlled preparation circuits of bounded arity for the exact
physical Gibbs state have a logarithmic depth lower bound. -/
def HasNativeColdGibbsDepthLowerBound (β : ℝ) : Prop :=
  ∃ (hZ : Function.Surjective ZChecks) (hX : Function.Surjective XChecks),
    ∀ (I : Type) [Fintype I] [DecidableEq I] (S : FiniteSubsystem I)
      (e : S.SelectedCoordinates ≃ Face A A G) (ρ : DensityOperator (Qubit.QubitRegister I)),
      IsIndependentQubitInput ρ → ∀ (arity : ℕ), 2 ≤ arity → ∀ layers : List (BoundedArityQubitLayer I arity),
        let n := Fintype.card (Face A A G)
        let P := reindexCSSCheck e ZChecks
        let Q := reindexCSSCheck e XChecks
        let horth := reindexCSSChecks_orthogonal e ZChecks XChecks (nativeChecks_orthogonal L R H J KA KB)
        (boundedArityCircuitOutputChannel layers S).mapDensity ρ =
          nativeGibbs P Q horth (reindexCSSCheck_surjective e ZChecks hZ) (reindexCSSCheck_surjective e XChecks hX)
            (checkSectorGap n) β →
          Real.log n / (6 * Real.log arity) ≤ layers.length

set_option synthInstance.maxSize 16384 in
set_option maxHeartbeats 1200000 in
omit [DecidableEq A] in
theorem nativeColdGibbsDepthLowerBound_of_energy {rho lam β : ℝ}
    (hD : HasNativePreparationDepthLowerBounds L R H J KA KB rho lam)
    (ha : 0 < nativeRelativeSoundnessRadius rho (Fintype.card A) lam)
    (hLarge : (64 / (nativeRelativeSoundnessRadius rho (Fintype.card A) lam) ^ 2) ^ 2 ≤
      (Fintype.card (Face A A G) : ℝ))
    (hβ : 0 ≤ β) (hCold : violationProbability (β / 2) < nativeNormalizedEnergyThreshold rho (Fintype.card A) lam) :
    HasNativeColdGibbsDepthLowerBound L R H J KA KB β := by
  obtain ⟨hZ, hX, hZpos, hZn, hXpos, hXn, hD⟩ := hD
  refine ⟨hZ, hX, fun I _ _ S e ρ hp arity hArity layers hExact => ?_⟩
  let n := Fintype.card (Face A A G)
  let P := reindexCSSCheck e ZChecks
  let Q := reindexCSSCheck e XChecks
  let horth := reindexCSSChecks_orthogonal e ZChecks XChecks (nativeChecks_orthogonal L R H J KA KB)
  let out := (boundedArityCircuitOutputChannel layers S).mapDensity ρ
  let σ := nativeGibbs P Q horth (reindexCSSCheck_surjective e ZChecks hZ) (reindexCSSCheck_surjective e XChecks hX)
    (checkSectorGap n) β
  have hσ : out = σ := hExact
  have hTrace : physicalTraceDistance out σ ≤ 0 := by
    rw [hσ, physicalTraceDistance, sub_self, (traceNorm_eq_zero_iff _).mpr rfl, zero_div]
  have hZprob := nativeThermalBitProbability_le (n := n) (m := Fintype.card ZLabels)
    hβ (by exact_mod_cast hZpos) (by exact_mod_cast hZn)
  have hXprob := nativeThermalBitProbability_le (n := n) (m := Fintype.card XLabels)
    hβ (by exact_mod_cast hXpos) (by exact_mod_cast hXn)
  have hCondition : (violationProbability (β * n / (2 * Fintype.card ZLabels)) +
       violationProbability (β * n / (2 * Fintype.card XLabels))) / 2 + 0 <
       nativeNormalizedEnergyThreshold rho (Fintype.card A) lam := by
    linarith only [hZprob, hXprob, hCold]
  have hDepth := (hD I S e ρ hp arity (by omega) layers).2 β 0 hCondition hTrace
  exact (nativePreparationDepth_logarithmic ha n arity layers.length Fintype.card_pos hArity hLarge hDepth).2

end

end QLDPCEncoding
