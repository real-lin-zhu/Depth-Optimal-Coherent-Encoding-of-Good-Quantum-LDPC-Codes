import QLDPCEncoding.Incidence
import QEC.Coding.CSS.Distance

/-!
# Semantic CSS distance from the incidence estimate

The two sector witnesses use physical bit weights. Lean-QECert provides
the passage from the two attained sector minima to the Pauli distance.
-/

namespace QLDPCEncoding

open QEC.Coding QEC.Coding.PauliSymplectic QEC.Coding.StabilizerCode

structure MinimumLineWitness (ρ Δ lam g : ℝ) (d : ℕ) where
  active : ℝ
  active_pos : 0 < active
  active_le : active ≤ 2 * d / (ρ * Δ)
  incidence : spectralMargin ρ lam * active ≤ quadraticCoefficient ρ Δ * active ^ 2 / g

theorem css_distance_of_minimum_lines
    {ι κZ κX : Type} [Fintype ι] [DecidableEq ι] [Fintype κZ] [Fintype κX]
    (P : Word (ZMod 2) ι →ₗ[ZMod 2] Word (ZMod 2) κZ)
    (Q : Word (ZMod 2) ι →ₗ[ZMod 2] Word (ZMod 2) κX)
    (horth : ∀ p q, wordPairing (parityCheckRow P p) (parityCheckRow Q q) = 0)
    {ρ Δ lam g : ℝ} (hρ : 0 < ρ) (hΔ : 0 < Δ) (hg : 0 < g)
    (hn : (Fintype.card ι : ℝ) = Δ ^ 2 * g)
    {dX dZ : ℕ} (hX : CSSXLogicalMinimumDistance P Q dX)
    (hZ : CSSZLogicalMinimumDistance P Q dZ)
    (xLines : MinimumLineWitness ρ Δ lam g dX)
    (zLines : MinimumLineWitness ρ Δ lam g dZ) :
    ∃ d : ℕ, SemanticStabilizerDistance
        (binaryCSSSourceValidStabilizerOfParityChecks P Q horth) d ∧
      relativeDistanceBound ρ Δ lam * Fintype.card ι ≤ d := by
  refine ⟨min dX dZ, binaryCSSStabilizerDistance_eq_min_logicalDistances P Q horth hX hZ, ?_⟩
  have hblock : 0 < Δ ^ 2 * g := mul_pos (pow_pos hΔ 2) hg
  have hx := (le_div_iff₀ hblock).mp (relative_distance_of_minimum_lines hρ hΔ hg
    xLines.active_pos xLines.active_le xLines.incidence)
  have hz := (le_div_iff₀ hblock).mp (relative_distance_of_minimum_lines hρ hΔ hg
    zLines.active_pos zLines.active_le zLines.incidence)
  rw [hn]
  rcases le_total dX dZ with h | h
  · simpa [min_eq_left h] using hx
  · simpa [min_eq_right h] using hz

end QLDPCEncoding
