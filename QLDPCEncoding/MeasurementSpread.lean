import QLDPCEncoding.Thermalization
import Mathlib.Analysis.InnerProductSpace.Trace

/-!
# Measurement spread from anticommuting observables

If two self-adjoint involutions anticommute, at least one has both
signs with constant Born probability. Removing a small bad event
leaves both signs with constant probability.
-/

namespace QLDPCEncoding

open QEC.Semantics
open scoped ComplexOrder

noncomputable section

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteQuantumSystem H]

def realExpectation (ρ : DensityOperator H) (A : Operator H) : ℝ :=
  (LinearMap.trace ℂ H (A * ρ.toOperator)).re

private theorem expectation_add (ρ : DensityOperator H) (A B : Operator H) :
    realExpectation ρ (A + B) = realExpectation ρ A + realExpectation ρ B := by
  simp [realExpectation, add_mul]

private theorem expectation_neg (ρ : DensityOperator H) (A : Operator H) :
    realExpectation ρ (-A) = -realExpectation ρ A := by
  simp [realExpectation]

private theorem expectation_sub (ρ : DensityOperator H) (A B : Operator H) :
    realExpectation ρ (A - B) = realExpectation ρ A - realExpectation ρ B := by
  simp [sub_eq_add_neg, expectation_add, expectation_neg]

private theorem expectation_one (ρ : DensityOperator H) : realExpectation ρ 1 = 1 := by
  simp [realExpectation, ρ.trace_one]

private theorem expectation_adjoint_square_nonneg (ρ : DensityOperator H) (T : Operator H) :
    0 ≤ realExpectation ρ (LinearMap.adjoint T * T) := by
  have h := (ρ.positive.conj_adjoint T).trace_nonneg
  change 0 ≤ LinearMap.trace ℂ H (T * ρ.toOperator * LinearMap.adjoint T) at h
  rw [LinearMap.trace_mul_comm, ← mul_assoc] at h
  exact Complex.nonneg_iff.mp h |>.1

private theorem expectation_add_le_of_anticommute (ρ : DensityOperator H) (A B : Operator H)
    (hA : LinearMap.adjoint A = A) (hB : LinearMap.adjoint B = B)
    (hAsq : A * A = 1) (hBsq : B * B = 1) (hAB : A * B = -(B * A)) :
    realExpectation ρ A + realExpectation ρ B ≤ 3 / 2 := by
  let T := A + B - 1
  have hT : LinearMap.adjoint T = T := by
    change LinearMap.adjoint (A + B - 1) = _
    rw [map_sub, map_add, hA, hB, LinearMap.adjoint_one]
  have hsq : T * T = 1 + 1 + 1 - (A + A) - (B + B) := by
    dsimp only [T]
    rw [sub_mul, mul_sub, mul_sub, add_mul, mul_add, mul_add, hAsq, hBsq, hAB, mul_one, one_mul, one_mul]
    abel
  have h := expectation_adjoint_square_nonneg ρ T
  rw [hT, hsq] at h
  simp only [expectation_sub, expectation_add, expectation_one] at h
  linarith only [h]

theorem abs_expectation_le_of_anticommute (ρ : DensityOperator H) (A B : Operator H)
    (hA : LinearMap.adjoint A = A) (hB : LinearMap.adjoint B = B)
    (hAsq : A * A = 1) (hBsq : B * B = 1) (hAB : A * B = -(B * A)) :
    |realExpectation ρ A| ≤ 3 / 4 ∨ |realExpectation ρ B| ≤ 3 / 4 := by
  have hAn : LinearMap.adjoint (-A) = -A := by rw [map_neg, hA]
  have hBn : LinearMap.adjoint (-B) = -B := by rw [map_neg, hB]
  have ha : (-A) * (-A) = 1 := by simpa only [neg_mul_neg] using hAsq
  have hb : (-B) * (-B) = 1 := by simpa only [neg_mul_neg] using hBsq
  by_contra! h
  obtain ⟨ha', hb'⟩ := h
  rcases le_total 0 (realExpectation ρ A) with hposA | hnegA <;>
    rcases le_total 0 (realExpectation ρ B) with hposB | hnegB
  · rw [abs_of_nonneg hposA] at ha'
    rw [abs_of_nonneg hposB] at hb'
    linarith only [ha', hb', expectation_add_le_of_anticommute ρ A B hA hB hAsq hBsq hAB]
  · rw [abs_of_nonneg hposA] at ha'
    rw [abs_of_nonpos hnegB] at hb'
    have h' := expectation_add_le_of_anticommute ρ A (-B) hA hBn hAsq hb (by simp [hAB])
    rw [expectation_neg] at h'
    linarith only [ha', hb', h']
  · rw [abs_of_nonpos hnegA] at ha'
    rw [abs_of_nonneg hposB] at hb'
    have h' := expectation_add_le_of_anticommute ρ (-A) B hAn hB ha hBsq (by simp [hAB])
    rw [expectation_neg] at h'
    linarith only [ha', hb', h']
  · rw [abs_of_nonpos hnegA] at ha'
    rw [abs_of_nonpos hnegB] at hb'
    have h' := expectation_add_le_of_anticommute ρ (-A) (-B) hAn hBn ha hb (by simpa only [neg_mul_neg] using hAB)
    simp only [expectation_neg] at h'
    linarith only [ha', hb', h']

variable {ι : Type} [Fintype ι]

def basisBornProbability (b : OrthonormalBasis ι ℂ H) (ρ : DensityOperator H) (i : ι) : ℝ :=
  (inner ℂ (b i) (ρ.toOperator (b i))).re

theorem basisBornProbability_nonneg (b : OrthonormalBasis ι ℂ H) (ρ : DensityOperator H) (i : ι) :
    0 ≤ basisBornProbability b ρ i := by
  have h := ρ.positive.re_inner_nonneg_right (b i)
  simpa [basisBornProbability] using h

theorem basisBornProbability_sum_one (b : OrthonormalBasis ι ℂ H) (ρ : DensityOperator H) :
    ∑ i, basisBornProbability b ρ i = 1 := by
  simp only [basisBornProbability, ← Complex.re_sum, ← LinearMap.trace_eq_sum_inner ρ.toOperator b,
    ρ.trace_one, Complex.one_re]

theorem realExpectation_of_basis_eigenvalues (b : OrthonormalBasis ι ℂ H) (ρ : DensityOperator H)
    (A : Operator H) (eigenvalue : ι → ℝ) (h : ∀ i, A (b i) = (eigenvalue i : ℂ) • b i) :
    realExpectation ρ A = ∑ i, eigenvalue i * basisBornProbability b ρ i := by
  unfold realExpectation
  rw [LinearMap.trace_mul_comm, LinearMap.trace_eq_sum_inner _ b, Complex.re_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Module.End.mul_apply, h i, map_smul, inner_smul_right]
  simp [basisBornProbability, Complex.mul_re]

/-- Each sign retains at least one sixteenth of the Born mass after
discarding an event of at most one sixteenth of the total mass. -/
theorem basisBornProbability_two_signs
    (b : OrthonormalBasis ι ℂ H) (ρ : DensityOperator H) (A : Operator H)
    (positive good : ι → Prop) [DecidablePred positive] [DecidablePred good]
    (hA : ∀ i, A (b i) = (if positive i then (1 : ℂ) else -1) • b i)
    (hmean : |realExpectation ρ A| ≤ 3 / 4)
    (hgood : (∑ i ∈ Finset.univ.filter (fun i => ¬good i), basisBornProbability b ρ i) ≤ 1 / 16) :
    (1 : ℝ) / 16 ≤ ∑ i ∈ Finset.univ.filter (fun i => good i ∧ positive i), basisBornProbability b ρ i ∧
    (1 : ℝ) / 16 ≤ ∑ i ∈ Finset.univ.filter (fun i => good i ∧ ¬positive i), basisBornProbability b ρ i := by
  classical
  let p := basisBornProbability b ρ
  have hsign : realExpectation ρ A =
      (∑ i ∈ Finset.univ.filter positive, p i) - (∑ i ∈ Finset.univ.filter (fun i => ¬positive i), p i) := by
    have he : ∀ i, A (b i) = ((if positive i then 1 else -1 : ℝ) : ℂ) • b i := by
      intro i
      by_cases hi : positive i <;> simpa [hi] using hA i
    rw [realExpectation_of_basis_eigenvalues b ρ A _ he, Finset.sum_filter, Finset.sum_filter,
      ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi : positive i <;> simp [hi, p]
  have hsum : (∑ i ∈ Finset.univ.filter positive, p i) + (∑ i ∈ Finset.univ.filter (fun i => ¬positive i), p i) = 1 := by
    exact (Finset.sum_filter_add_sum_filter_not Finset.univ positive p).trans (basisBornProbability_sum_one b ρ)
  have keep (s : ι → Prop) [DecidablePred s] (hs : (1 : ℝ) / 8 ≤ ∑ i ∈ Finset.univ.filter s, p i) :
      (1 : ℝ) / 16 ≤ ∑ i ∈ Finset.univ.filter (fun i => good i ∧ s i), p i := by
    have hpart := Finset.sum_filter_add_sum_filter_not (Finset.univ.filter s) good p
    have hsub : ((Finset.univ.filter s).filter (fun i => ¬good i)) ⊆ Finset.univ.filter (fun i => ¬good i) := by
      intro i hi
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩
    have hpartBad := (Finset.sum_le_sum_of_subset_of_nonneg hsub
      (fun i _ _ => basisBornProbability_nonneg b ρ i)).trans hgood
    simp only [Finset.filter_filter] at hpart hpartBad
    have hset : (Finset.univ.filter (fun i => s i ∧ good i)) = Finset.univ.filter (fun i => good i ∧ s i) := by
      ext i
      simp [and_comm]
    rw [hset] at hpart
    linarith only [hpart, hpartBad, hs]
  obtain ⟨hl, hu⟩ := abs_le.mp hmean
  constructor
  · apply keep positive
    linarith only [hsign, hsum, hl]
  · apply keep (fun i => ¬positive i)
    linarith only [hsign, hsum, hu]

end

end QLDPCEncoding
