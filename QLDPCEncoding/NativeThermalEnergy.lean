import QLDPCEncoding.NativeGibbs

/-!
# Energy of the exact native Gibbs state

The preparation gaps set the independent bit probabilities. A check
Hamiltonian with any other gaps still has the same eigenvectors, so its
mean energy is the sum of its gaps weighted by those probabilities.
-/

namespace QLDPCEncoding

open QEC.Coding QEC.Coding.CSSGibbs QEC.Semantics

noncomputable section

theorem sum_syndromeBitProbability (t : ℝ) : ∑ b : Bit, syndromeBitProbability t b = 1 := by
  have he : (Finset.univ : Finset Bit) = {0, 1} := by decide
  simp [he, syndromeBitProbability]

private theorem sum_product_at_bit {κ : Type} [Fintype κ] [DecidableEq κ]
    (p : κ → Bit → ℝ) (hp : ∀ a, ∑ b, p a b = 1) (a : κ) (f : Bit → ℝ) :
    (∑ s : Bits κ, (∏ i, p i (s i)) * f (s a)) = ∑ b, p a b * f b := by
  let q : κ → Bit → ℝ := fun i b => p i b * if i = a then f b else 1
  have h₁ (s : Bits κ) : (∏ i, q i (s i)) = (∏ i, p i (s i)) * f (s a) := by
    unfold q
    rw [Finset.prod_mul_distrib, Finset.prod_ite_eq', if_pos (Finset.mem_univ a)]
  have h₂ (i : κ) : (∑ b, q i b) = if i = a then ∑ b, p a b * f b else 1 := by
    by_cases h : i = a
    · subst i
      simp [q]
    · simp [q, h, hp i]
  simp_rw [← h₁]
  rw [← Fintype.prod_sum]
  simp_rw [h₂]
  rw [Finset.prod_ite_eq', if_pos (Finset.mem_univ a)]

private theorem mean_syndromeEnergy {κ : Type} [Fintype κ] [DecidableEq κ]
    (gap energy : κ → ℝ) (β : ℝ) :
    (∑ s : Bits κ, (∏ a, syndromeBitProbability (β * gap a) (s a)) * syndromeEnergy energy s) =
      ∑ a, energy a * violationProbability (β * gap a) := by
  simp only [syndromeEnergy, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  rw [sum_product_at_bit (fun i => syndromeBitProbability (β * gap i)) (fun i => sum_syndromeBitProbability _) a
    (fun b : Bit => if b = 0 then 0 else energy a)]
  have he : (Finset.univ : Finset Bit) = {0, 1} := by decide
  simp [he, syndromeBitProbability, mul_comm]

variable {ι κZ κX : Type} [Fintype ι] [DecidableEq ι]
  [Fintype κZ] [DecidableEq κZ] [Fintype κX] [DecidableEq κX]
variable (P : Bits ι →ₗ[Bit] Bits κZ) (Q : Bits ι →ₗ[Bit] Bits κX)
  (horth : ∀ p q, wordPairing (parityCheckRow P p) (parityCheckRow Q q) = 0)
  (hP : Function.Surjective P) (hQ : Function.Surjective Q)

/-- The expected weighted number of violations has the independent-bit formula. -/
theorem nativeGibbs_expected_energy (gap energy : κZ ⊕ κX → ℝ) (β : ℝ) :
    (LinearMap.trace ℂ (Qubit.QubitRegister ι)
      (nativeHamiltonian P Q energy * (nativeGibbs P Q horth hP hQ gap β).toOperator)).re =
        ∑ a, energy a * violationProbability (β * gap a) := by
  let b := syndromeBasis P Q horth hP hQ
  let f (s : Bits (κZ ⊕ κX)) := ∏ a, syndromeBitProbability (β * gap a) (s a)
  let m : ℝ := CSSGibbs.multiplicity P Q
  let Y := nativeHamiltonian P Q energy * (nativeGibbs P Q horth hP hQ gap β).toOperator
  have hdiag (j : SyndromeIndex P Q) : Y (b j) = ((m⁻¹ * f j.1 * syndromeEnergy energy j.1 : ℝ) : ℂ) • b j := by
    change nativeHamiltonian P Q energy ((nativeGibbs P Q horth hP hQ gap β).toOperator (b j)) = _
    rw [nativeGibbs_independent_on_basis P Q horth hP hQ gap β j, map_smul,
      nativeHamiltonian_on_basis P Q horth hP hQ energy j, smul_smul]
    simp only [Complex.ofReal_mul, m, f, b]
  change (LinearMap.trace ℂ (Qubit.QubitRegister ι) Y).re = _
  calc
    _ = ∑ j : SyndromeIndex P Q, m⁻¹ * f j.1 * syndromeEnergy energy j.1 := by
      rw [LinearMap.trace_eq_matrix_trace ℂ b.toBasis, Matrix.trace, Complex.re_sum]
      apply Finset.sum_congr rfl
      intro j _
      change (((LinearMap.toMatrix b.toBasis b.toBasis) Y) j j).re = _
      rw [LinearMap.toMatrix_apply]
      change ((b.toBasis.repr (Y (b j))) j).re = _
      rw [hdiag, map_smul]
      simp [Finsupp.smul_apply, Module.Basis.repr_self]
    _ = ∑ s : Bits (κZ ⊕ κX), f s * syndromeEnergy energy s := by
      rw [Fintype.sum_prod_type]
      apply Finset.sum_congr rfl
      intro s _
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have hm : m ≠ 0 := by
        change (CSSGibbs.multiplicity P Q : ℝ) ≠ 0
        exact_mod_cast (multiplicity_pos P Q).ne'
      change m * (m⁻¹ * f s * syndromeEnergy energy s) = _
      rw [← mul_assoc, ← mul_assoc, mul_inv_cancel₀ hm, one_mul]
    _ = _ := mean_syndromeEnergy gap energy β

/-- Gaps when each of the two native check sectors carries half of the weight. -/
def checkSectorGap {κZ κX : Type} [Fintype κZ] [Fintype κX] (scale : ℝ) : κZ ⊕ κX → ℝ :=
  Sum.elim (fun _ => scale / (2 * (Fintype.card κZ : ℝ))) (fun _ => scale / (2 * (Fintype.card κX : ℝ)))

/-- At the manuscript's normalization the mean energy is the average
of the X and Z violation probabilities. -/
theorem nativeGibbs_normalized_energy [Nonempty κZ] [Nonempty κX] (n β : ℝ) :
    (LinearMap.trace ℂ (Qubit.QubitRegister ι) (nativeHamiltonian P Q (checkSectorGap 1) *
      (nativeGibbs P Q horth hP hQ (checkSectorGap n) β).toOperator)).re =
      (violationProbability (β * n / (2 * Fintype.card κZ)) +
        violationProbability (β * n / (2 * Fintype.card κX))) / 2 := by
  rw [nativeGibbs_expected_energy, Fintype.sum_sum_type]
  simp only [checkSectorGap, Sum.elim_inl, Sum.elim_inr, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, ← mul_div_assoc β n]
  have hZ : (Fintype.card κZ : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hX : (Fintype.card κX : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  field_simp

end

end QLDPCEncoding
