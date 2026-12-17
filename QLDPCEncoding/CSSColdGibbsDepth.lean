import QLDPCEncoding.NativeLowEnergyDepth

namespace QLDPCEncoding

open QEC.Coding QEC.Coding.CSSGibbs QEC.Coding.PauliSymplectic
  QEC.Coding.StabilizerCode QEC.Semantics

noncomputable section

/-- A common gap for every independent check, including when the two sectors
have different numbers of checks. -/
def uniformCheckGap {κZ κX : Type} [Fintype κZ] [Fintype κX]
    (n : ℝ) (_ : κZ ⊕ κX) : ℝ :=
  n / (Fintype.card κZ + Fintype.card κX : ℝ)

/-- For the Tanner family the two sectors have equal size, so the
sector-normalized and uniform Hamiltonians use the same check gap. -/
theorem uniformCheckGap_eq_checkSectorGap {κZ κX : Type} [Fintype κZ] [Fintype κX]
    (h : Fintype.card κZ = Fintype.card κX) (n : ℝ) :
    (uniformCheckGap n : κZ ⊕ κX → ℝ) = checkSectorGap n := by
  funext a
  cases a <;> simp [uniformCheckGap, checkSectorGap, h, two_mul]

private theorem uniformGibbs_energy_le {ι κZ κX : Type} [Fintype ι] [DecidableEq ι]
    [Fintype κZ] [DecidableEq κZ] [Nonempty κZ] [Fintype κX] [DecidableEq κX] [Nonempty κX]
    (P : Bits ι →ₗ[Bit] Bits κZ) (Q : Bits ι →ₗ[Bit] Bits κX)
    (horth : ∀ p q, wordPairing (parityCheckRow P p) (parityCheckRow Q q) = 0)
    (hP : Function.Surjective P) (hQ : Function.Surjective Q) (n β η : ℝ)
    (σ : DensityOperator (Qubit.QubitRegister ι))
    (hD : physicalTraceDistance σ (nativeGibbs P Q horth hP hQ (uniformCheckGap n) β) ≤ η) :
    realExpectation σ (nativeHamiltonian P Q (checkSectorGap 1)) ≤
      violationProbability (β * (n / (Fintype.card κZ + Fintype.card κX : ℝ))) + η := by
  let ρ := nativeGibbs P Q horth hP hQ (uniformCheckGap n) β
  have hnear := (le_abs_self _).trans ((nativeNormalized_energy_gap P Q σ ρ).trans hD)
  have henergy := nativeGibbs_expected_energy P Q horth hP hQ (uniformCheckGap n) (checkSectorGap 1) β
  change (LinearMap.trace ℂ _ (nativeHamiltonian P Q (checkSectorGap 1) * ρ.toOperator)).re = _ at henergy
  have hsum : ∑ a : κZ ⊕ κX, checkSectorGap 1 a = 1 := by
    simp only [checkSectorGap, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hz : (Fintype.card κZ : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    have hx : (Fintype.card κX : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    field_simp <;> ring
  simp only [uniformCheckGap, ← Finset.sum_mul, hsum, one_mul] at henergy
  change (LinearMap.trace ℂ _ (nativeHamiltonian P Q (checkSectorGap 1) * σ.toOperator)).re ≤ _
  linarith only [hnear, henergy]

/-- Proposition 6.2. The inverse-temperature and trace-distance thresholds
are uniform in the code, the circuit wires and the number of discarded wires.
The soundness constant C is the reciprocal of the check violations per unit
of reduced weight. The two sector sizes may be unequal. -/
theorem cssColdGibbsDepth (α C : ℝ) (hα : 0 < α) (hC : 0 ≤ C) :
    ∃ β₀ η : ℝ, 0 < β₀ ∧ 0 < η ∧
      ∀ {I κZ κX : Type} [Fintype I] [DecidableEq I]
        [Fintype κZ] [DecidableEq κZ] [Nonempty κZ]
        [Fintype κX] [DecidableEq κX] [Nonempty κX]
        (S : FiniteSubsystem I)
        (P : Bits S.SelectedCoordinates →ₗ[Bit] Bits κZ)
        (Q : Bits S.SelectedCoordinates →ₗ[Bit] Bits κX)
        (horth : ∀ p q, wordPairing (parityCheckRow P p) (parityCheckRow Q q) = 0)
        (hP : Function.Surjective P) (hQ : Function.Surjective Q)
        {d : ℕ},
        SemanticStabilizerDistance (binaryCSSSourceValidStabilizerOfParityChecks P Q horth) d →
        let n := S.selected.card
        Fintype.card κZ + Fintype.card κX ≤ n →
        (64 / α ^ 2) ^ 2 ≤ (n : ℝ) →
        SmallWeightSoundness P (parityCheckRowCode Q).carrier (α * n) C →
        SmallWeightSoundness Q (parityCheckRowCode P).carrier (α * n) C →
        ∀ β ≥ β₀, ∀ (input : DensityOperator (Qubit.QubitRegister I)),
          IsIndependentQubitInput input → ∀ layers : List (BoundedArityQubitLayer I 2),
          physicalTraceDistance ((boundedArityCircuitOutputChannel layers S).mapDensity input)
            (nativeGibbs P Q horth hP hQ (uniformCheckGap n) β) ≤ η →
          Real.log n / (6 * Real.log 2) ≤ (layers.length : ℝ) := by
  let cutoff := α / (128 * (C + 1))
  let η := cutoff / 2
  have hcutoff : 0 < cutoff := by dsimp [cutoff]; positivity
  have hη : 0 < η := by dsimp [η]; positivity
  obtain ⟨β₀, hβ₀, hthreshold⟩ := exists_nativeThermalThreshold cutoff η
    (by dsimp [η]; linarith)
  refine ⟨β₀+1, η, by positivity, hη, ?_⟩
  intro I κZ κX _ _ _ _ _ _ _ _ S P Q horth hP hQ d hd
    n hCounts hLarge hSP hSQ β hβ input hProduct layers hTrace
  obtain ⟨x, z, hx, hz, hpair⟩ := exists_css_logical_pair_of_semanticDistance P Q horth hd
  let m : ℝ := (Fintype.card κZ : ℝ) + Fintype.card κX
  have hm : 0 < m := by dsimp [m]; positivity
  have hmn : m ≤ n := by dsimp [m]; exact_mod_cast hCounts
  have hn : 0 < (n : ℝ) := hm.trans_le hmn
  have hTemp := hthreshold β (by linarith) (2 * (n : ℝ)) m m hm (by linarith) hm (by linarith)
  have heq : β * (2 * (n : ℝ)) / (2 * m) = β * (n / m) := by ring
  rw [heq] at hTemp
  have hE := uniformGibbs_energy_le P Q horth hP hQ n β η _ hTrace
  have hEnergy : realExpectation ((boundedArityCircuitOutputChannel layers S).mapDensity input)
      (nativeHamiltonian P Q (checkSectorGap 1)) ≤ cutoff := by
    apply hE.trans
    change violationProbability (β * (n / m)) + η ≤ cutoff
    linarith only [hTemp]
  obtain ⟨prep, w, hw⟩ := exists_lowEnergy_productWord_of_independentInput layers S input hProduct
    (nativeHamiltonian P Q (checkSectorGap 1)) cutoff hEnergy
  let pureInput := recenteredInputBasis (oneQubitProductBasis prep) w
  have hInput (q : I) :
      (⟨{q}⟩ : FiniteSubsystem I).OperatorSupportedOnRegister (inputDeparture pureInput q) :=
    recenteredInputBasis_departure_supported _ w q (oneQubitProductBasis_departure_supported prep q)
  let ε := α * (n : ℝ) / (4 * (C + 1))
  have hε : 0 < ε := by dsimp [ε]; positivity
  have hεn : ε / (32 * (n : ℝ)) = cutoff := by
    dsimp [ε, cutoff]
    have hC' : C + 1 ≠ 0 := by positivity
    field_simp [hn.ne', hC']
    norm_num
  have hRadius : 4 * C * ε ≤ α * (n : ℝ) := by
    dsimp [ε]
    rw [← mul_div_assoc]
    apply (div_le_iff₀ (by positivity)).mpr
    nlinarith only [show 0 ≤ α * (n : ℝ) by positivity]
  have hVar := css_boundedArityCircuit_lowEnergy_depth_bound_of_pair S P Q horth pureInput hInput
    (by decide : 1 ≤ 2) x z hx hz hpair hSP hSQ hC hε hRadius
    (by exact_mod_cast (show Fintype.card κZ ≤ n by omega))
    (by exact_mod_cast (show Fintype.card κX ≤ n by omega))
    layers (hw.trans_eq hεn.symm)
  have hn' : 0 < n := by exact_mod_cast hn
  have hlog := log_depth_of_linear_radius_arity n layers.length 2 α (α * n) hn' hα le_rfl hVar
  exact (nativePreparationDepth_logarithmic hα n 2 layers.length hn' (by decide) hLarge hlog).2

end
end QLDPCEncoding
