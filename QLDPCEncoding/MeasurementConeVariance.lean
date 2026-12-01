import QLDPCEncoding.MeasuredLightCones
import QLDPCEncoding.MeasurementVarianceOperator

/-!
# Variance bound from the output support of the transported probes

A diagonal function can be made constant within a probe's cone by
zeroing the cone coordinates. It then commutes with the probe. The
remaining variation costs only the measured sites of that cone.
-/

namespace QLDPCEncoding

open QEC.Semantics

noncomputable section

variable {H J : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteQuantumSystem H] [Fintype J]

private theorem diagonalObservable_sub (b : OrthonormalBasis J ℂ H) (f g : J → ℝ) :
    diagonalObservable b (fun j => f j - g j) = diagonalObservable b f - diagonalObservable b g := by
  apply b.toBasis.ext
  intro j
  change diagonalObservable b (fun j => f j - g j) (b j) =
    diagonalObservable b f (b j) - diagonalObservable b g (b j)
  simp [Complex.ofReal_sub, sub_smul]

private theorem commute_diagonalObservable_of_entries (b : OrthonormalBasis J ℂ H) (g : J → ℝ) (A : Operator H)
    (hA : ∀ i j, g i ≠ g j → inner ℂ (b i) (A (b j)) = 0) :
    Commute A (diagonalObservable b g) := by
  show A * diagonalObservable b g = diagonalObservable b g * A
  apply b.toBasis.ext
  intro j
  change A (diagonalObservable b g (b j)) = diagonalObservable b g (A (b j))
  apply b.repr.injective
  apply PiLp.ext
  intro i
  rw [b.repr_apply_apply, b.repr_apply_apply, diagonalObservable_on_basis, map_smul, inner_smul_right,
    diagonalObservable_inner]
  by_cases hi : g i = g j
  · rw [hi]
  · rw [hA i j hi, mul_zero, mul_zero]

variable {I : Type} [Fintype I] [DecidableEq I]

/-- Locality of the transported single-site departures bounds the
variance by the squares of the measured parts of their supports. -/
theorem measurementVariance_le_cones
    (input readout : OrthonormalBasis (Bits I) ℂ H) (U : H ≃ₗᵢ[ℂ] H)
    (cones : I → Finset I) (measured : Finset I) (f : Bits I → ℝ)
    (hL : ∀ a b, |f a - f b| ≤ ((measured.filter fun j => a j ≠ b j).card : ℝ))
    (hcone : ∀ q a b, (∃ j ∉ cones q, a j ≠ b j) →
      inner ℂ (readout a) (outputDeparture input U q (readout b)) = 0) :
    measurementVariance (vectorMeasurementProbability readout (U (input 0))) f ≤
      ∑ q : I, (((cones q ∩ measured).card : ℕ) : ℝ) ^ 2 := by
  classical
  let ψ := U (input 0)
  let p := vectorMeasurementProbability readout ψ
  let centered (w : Bits I) := f w - measurementMean p f
  have hψ : ‖ψ‖ = 1 := by simp [ψ]
  have perSite (q : I) : ‖outputDeparture input U q (diagonalObservable readout centered ψ)‖ ^ 2 ≤
      (((cones q ∩ measured).card : ℕ) : ℝ) ^ 2 := by
    let cone := cones q
    let masked (w : Bits I) (j : I) := if j ∈ cone then 0 else w j
    let B := outputDeparture input U q
    let g (w : Bits I) := centered (masked w)
    have hg (a b : Bits I) (hne : g a ≠ g b) : ∃ j ∉ cone, a j ≠ b j := by
      by_contra! h
      apply hne
      have hc : masked a = masked b := by
        funext j
        by_cases hj : j ∈ cone
        · simp [masked, hj]
        · simp [masked, hj, h j hj]
      exact congrArg centered hc
    have hcomm := commute_diagonalObservable_of_entries readout g B (fun a b hne => hcone q a b (hg a b hne))
    have hBg : B (diagonalObservable readout g ψ) = 0 := by
      have h := congrArg (fun T : Operator H => T ψ) hcomm.eq
      change B (diagonalObservable readout g ψ) = diagonalObservable readout g (B ψ) at h
      rw [h, show B ψ = 0 from outputDeparture_on_input input U q, map_zero]
    have hdiff (w : Bits I) : |centered w - g w| ≤ (cone ∩ measured).card := by
      have hsub : measured.filter (fun j => w j ≠ masked w j) ⊆ cone ∩ measured := by
        intro j hj
        obtain ⟨hm, hne⟩ := Finset.mem_filter.mp hj
        apply Finset.mem_inter.mpr
        refine ⟨?_, hm⟩
        by_contra hn
        exact hne (by simp [masked, hn])
      have he : centered w - g w = f w - f (masked w) := by dsimp [centered, g]; ring
      rw [he]
      exact (hL w (masked w)).trans (by exact_mod_cast Finset.card_le_card hsub)
    have hEq : B (diagonalObservable readout centered ψ) =
        B (diagonalObservable readout (fun w => centered w - g w) ψ) := by
      rw [diagonalObservable_sub readout centered g, LinearMap.sub_apply, map_sub, hBg, sub_zero]
    rw [hEq]
    exact (outputDeparture_norm_sq_le input U q _).trans
      (by simpa only [hψ, one_pow, mul_one] using
        diagonalObservable_norm_bound readout ψ _ (Nat.cast_nonneg (cone ∩ measured).card) hdiff)
  exact (measurementVariance_le_transported_departures input readout U f).trans
    (Finset.sum_le_sum fun q _ => perSite q)

/-- In a matching circuit the cone squares are bounded by the number
of retained sites times eight to the circuit depth. -/
theorem measurementVariance_le_forward_cones
    (input readout : OrthonormalBasis (Bits I) ℂ H) (U : H ≃ₗᵢ[ℂ] H)
    (layers : List (Equiv.Perm I)) (measured : Finset I) (f : Bits I → ℝ)
    (hL : ∀ a b, |f a - f b| ≤ ((measured.filter fun j => a j ≠ b j).card : ℝ))
    (hcone : ∀ q a b, (∃ j ∉ lightCone layers {q}, a j ≠ b j) →
      inner ℂ (readout a) (outputDeparture input U q (readout b)) = 0) :
    measurementVariance (vectorMeasurementProbability readout (U (input 0))) f ≤
      (2 ^ (3 * layers.length) * measured.card : ℕ) := by
  exact (measurementVariance_le_cones input readout U (fun q => lightCone layers {q}) measured f hL hcone).trans
    (by exact_mod_cast sum_measuredLightCones_sq_le layers measured)

end

end QLDPCEncoding
