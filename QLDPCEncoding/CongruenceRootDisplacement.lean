import QLDPCEncoding.CongruenceDisplacement
import QLDPCEncoding.CongruenceRadicalEstimate
import QLDPCEncoding.CongruenceRootGroups

/-!
# Uniform control of all even elementary translations in `SL₃`

For each even elementary matrix choose a third index. The two entries
in its column form the radical, and the two remaining root directions
give the normalizing shears checked by the Fourier estimate.
-/

namespace QLDPCEncoding.CongruenceSeed

noncomputable section

/-- Control of the twelve specified elementary steps controls every
even transvection, with a constant independent of the congruence level. -/
theorem slThree_evenTransvection_displacement_le (t : ℕ) [Fintype (Group (Fin 3) t)]
    (f : Group (Fin 3) t → ℂ) (epsilon : ℝ) (he : 0 ≤ epsilon)
    (hf : (∑ g, ‖f g‖ ^ 2) ≤ 1)
    (hGen : ∀ {a b : Fin 3} (hab : a ≠ b) (z : ℤ), z = 1 ∨ z = -1 →
      rightDisplacementSq f (evenIntegerTransvection t hab z) ≤ epsilon ^ 2)
    {a c : Fin 3} (hac : a ≠ c) (x : EvenEntry t) :
    rightDisplacementSq f (evenTransvection hac x) ≤ 16 * epsilon ^ 2 / outsidePhasePenalty + 64 * epsilon := by
  have hThird : ∀ a c : Fin 3, a ≠ c → ∃ b : Fin 3, b ≠ a ∧ b ≠ c := by decide
  obtain ⟨b, hba, hbc⟩ := hThird a c hac
  let i := columnRadical (t := t) hac hbc
  let vertical (z : ℤ) := evenIntegerTransvection t hba.symm (z / 2)
  let horizontal (z : ℤ) := evenIntegerTransvection t hba (z / 2)
  have hFirst : i (Multiplicative.ofAdd (1, 0)) = evenIntegerTransvection t hac 1 := by
    dsimp only [i]
    rw [columnRadical_first_axis]
    simp only [evenIntegerTransvection, Int.cast_one]
  have hSecond : i (Multiplicative.ofAdd (0, 1)) = evenIntegerTransvection t hbc 1 := by
    dsimp only [i]
    rw [columnRadical_second_axis]
    simp only [evenIntegerTransvection, Int.cast_one]
  have hx : rightDisplacementSq f (i (Multiplicative.ofAdd (1, 0))) ≤ epsilon ^ 2 :=
    hFirst.symm ▸ hGen hac 1 (.inl rfl)
  have hy : rightDisplacementSq f (i (Multiplicative.ofAdd (0, 1))) ≤ epsilon ^ 2 :=
    hSecond.symm ▸ hGen hbc 1 (.inl rfl)
  have hShear {j k : Fin 3} (hjk : j ≠ k) (z : ℤ) (hz : z = 4 ∨ z = -4) :
      rightDisplacementSq f (evenIntegerTransvection t hjk (z / 2)) ≤ (2 * epsilon) ^ 2 := by
    let s := evenIntegerTransvection t hjk (z / 4)
    have hz' : z / 4 = 1 ∨ z / 4 = -1 := by rcases hz with rfl | rfl <;> norm_num
    have hfactor : z / 4 + z / 4 = z / 2 := by rcases hz with rfl | rfl <;> norm_num
    have hs : s * s = evenIntegerTransvection t hjk (z / 2) := by
      exact (evenIntegerTransvection_add hjk (z / 4) (z / 4)).symm.trans (congrArg _ hfactor)
    rw [← hs]
    have hb : rightDisplacementSq f s ≤ epsilon ^ 2 := hGen hjk (z / 4) hz'
    exact (rightDisplacementSq_mul_le f s s).trans (by nlinarith only [hb])
  have hV (z : ℤ) (hz : z = 4 ∨ z = -4) (u : ZMod (2 ^ t) × ZMod (2 ^ t)) :
      i (Multiplicative.ofAdd u) * vertical z =
        vertical z * i (Multiplicative.ofAdd (horizontalFrequencyShear (-z) u)) := by
    have hfactor : 2 * (z / 2) = z := by rcases hz with rfl | rfl <;> norm_num
    simpa only [i, vertical, hfactor] using columnRadical_mul_horizontal hba.symm hac hbc (z / 2) u
  have hH (z : ℤ) (hz : z = 4 ∨ z = -4) (u : ZMod (2 ^ t) × ZMod (2 ^ t)) :
      i (Multiplicative.ofAdd u) * horizontal z =
        horizontal z * i (Multiplicative.ofAdd (verticalFrequencyShear (-z) u)) := by
    have hfactor : 2 * (z / 2) = z := by rcases hz with rfl | rfl <;> norm_num
    simpa only [i, horizontal, hfactor] using columnRadical_mul_vertical hba hac hbc (z / 2) u
  obtain ⟨u, rfl⟩ := (evenScalarEntry_surjective t) x
  rw [← columnRadical_first_axis hac hbc u]
  exact rightDisplacementSq_radical_le_of_shears i f vertical horizontal epsilon he hf hx hy
    (hShear hba.symm) (hShear hba) hV hH (u, 0)

end

end QLDPCEncoding.CongruenceSeed
