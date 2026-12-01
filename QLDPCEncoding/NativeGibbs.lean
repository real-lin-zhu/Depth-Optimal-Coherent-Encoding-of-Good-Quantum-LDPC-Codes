import QLDPCEncoding.SyndromeDiagonalization
import QEC.Semantics.Dynamics.Davies.Stationarity

/-!
# Gibbs state of the weighted native Hamiltonian

The excitation gaps are attached to the original signed check generators.
The exact operator exponential and the independent-bit distribution are
computed using their common Pauli-translated eigenbasis.
-/

namespace QLDPCEncoding

open QEC.Coding QEC.Coding.CSSGibbs QEC.Coding.PauliSymplectic QEC.Semantics
  QEC.Semantics.Davies QEC.Semantics.ThermalEncoding

noncomputable section

variable {ι κZ κX : Type} [Fintype ι] [DecidableEq ι]
  [Fintype κZ] [DecidableEq κZ] [Fintype κX] [DecidableEq κX]
variable (P : Bits ι →ₗ[Bit] Bits κZ) (Q : Bits ι →ₗ[Bit] Bits κX)
  (horth : ∀ p q, wordPairing (parityCheckRow P p) (parityCheckRow Q q) = 0)
  (hP : Function.Surjective P) (hQ : Function.Surjective Q)

/-- The cost of the violated rows for a prescribed syndrome. -/
def syndromeEnergy {κ : Type} [Fintype κ] (gap : κ → ℝ) (s : Bits κ) : ℝ :=
  ∑ a, if s a = 0 then 0 else gap a

/-- Each violation of row `a` contributes its literal energy gap. -/
def nativeHamiltonian (gap : κZ ⊕ κX → ℝ) : Operator (Qubit.QubitRegister ι) :=
  ∑ a, ((gap a : ℂ) / 2) • (1 - toQubitOperator (binaryCSSParityCheckGenerators P Q a))

private theorem phase_gap (c : ℝ) (b : Bit) :
    ((c : ℂ) / 2) * (1 - binaryPhaseScalar b) =
      ((if b = 0 then 0 else c : ℝ) : ℂ) := by
  by_cases h : b = 0
  · simp [binaryPhaseScalar, h]
  · simp [binaryPhaseScalar, h]
    ring

/-- The Hamiltonian eigenvalue of any vector with the prescribed check signs. -/
theorem nativeHamiltonian_on_sector (gap : κZ ⊕ κX → ℝ) (s : Bits (κZ ⊕ κX)) (v : Qubit.QubitRegister ι)
    (hv : ∀ a, toQubitOperator (binaryCSSParityCheckGenerators P Q a) v = binaryPhaseScalar (s a) • v) :
    nativeHamiltonian P Q gap v = (syndromeEnergy gap s : ℂ) • v := by
  rw [nativeHamiltonian, LinearMap.sum_apply, syndromeEnergy, Complex.ofReal_sum,
    Finset.sum_smul]
  apply Finset.sum_congr rfl
  intro a _
  have he : (1 - binaryPhaseScalar (s a)) • v = v - binaryPhaseScalar (s a) • v := by
    rw [sub_smul, one_smul]
  rw [LinearMap.smul_apply, LinearMap.sub_apply, Module.End.one_apply,
    hv a, ← he, smul_smul, phase_gap]

theorem nativeHamiltonian_on_basis (gap : κZ ⊕ κX → ℝ) (j : SyndromeIndex P Q) :
    nativeHamiltonian P Q gap (syndromeBasis P Q horth hP hQ j) =
      (syndromeEnergy gap j.1 : ℂ) • syndromeBasis P Q horth hP hQ j :=
  nativeHamiltonian_on_sector P Q gap j.1 _ (check_on_syndromeBasis P Q horth hP hQ j)

private theorem syndrome_exp_factor {κ : Type} [Fintype κ] (gap : κ → ℝ)
    (β : ℝ) (s : Bits κ) :
    Real.exp (-β * syndromeEnergy gap s) = ∏ a, boltzmannBit (β * gap a) (s a) := by
  rw [syndromeEnergy, Finset.mul_sum, Real.exp_sum]
  apply Finset.prod_congr rfl
  intro a _
  by_cases h : s a = 0 <;> simp [boltzmannBit, h]

private theorem sum_syndrome_exp {κ : Type} [Fintype κ] [DecidableEq κ]
    (gap : κ → ℝ) (β : ℝ) :
    (∑ s : Bits κ, Real.exp (-β * syndromeEnergy gap s)) =
      ∏ a, (1 + Real.exp (-(β * gap a))) := by
  classical
  simp_rw [syndrome_exp_factor]
  rw [← Fintype.prod_sum]
  have hb : (Finset.univ : Finset Bit) = {0, 1} := by decide
  simp [hb, boltzmannBit]

theorem gibbsProbability_syndromeEnergy {κ : Type} [Fintype κ] [DecidableEq κ]
    (gap : κ → ℝ) (β : ℝ) (s : Bits κ) :
    gibbsProbability β (syndromeEnergy gap) s = ∏ a, syndromeBitProbability (β * gap a) (s a) := by
  rw [gibbsProbability, gibbsPartitionFunction, syndrome_exp_factor, sum_syndrome_exp,
    ← Finset.prod_div_distrib]
  simp only [boltzmannBit_normalized]

def nativeGibbs (gap : κZ ⊕ κX → ℝ) (β : ℝ) : DensityOperator (Qubit.QubitRegister ι) :=
  spectralGibbsDensity (syndromeBasis P Q horth hP hQ)
    (fun j => syndromeEnergy gap j.1) β

/-- Multiplicity times the product of the single-check partition functions. -/
theorem nativePartition_formula (gap : κZ ⊕ κX → ℝ) (β : ℝ) :
    gibbsPartitionFunction β (fun j : SyndromeIndex P Q => syndromeEnergy gap j.1) =
      multiplicity P Q * ∏ a, (1 + Real.exp (-(β * gap a))) := by
  rw [gibbsPartitionFunction, Fintype.sum_prod_type]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    ← Finset.mul_sum, sum_syndrome_exp]

include horth hP hQ in
/-- The partition in `nativePartition_formula` is the trace of the
actual exponential of the weighted check Hamiltonian. -/
theorem nativePartition_eq_trace (gap : κZ ⊕ κX → ℝ) (β : ℝ) :
    ((multiplicity P Q : ℝ) * ∏ a, (1 + Real.exp (-(β * gap a))) : ℝ) =
      (LinearMap.trace ℂ (Qubit.QubitRegister ι)
        (NormedSpace.exp ((-β : ℂ) • LinearMap.toContinuousLinearMap
          (nativeHamiltonian P Q gap))).toLinearMap).re := by
  have he := gibbsPartitionFunction_eq_trace_exp
    (nativeHamiltonian P Q gap) (syndromeBasis P Q horth hP hQ)
    (fun j => syndromeEnergy gap j.1) (nativeHamiltonian_on_basis P Q horth hP hQ gap) β
  rw [nativePartition_formula] at he
  simpa only [Complex.ofReal_re] using congrArg Complex.re he

/-- Exact normalized operator exponential for the user's native generators. -/
theorem nativeGibbs_normalized_exp (gap : κZ ⊕ κX → ℝ) (β : ℝ) :
    (nativeGibbs P Q horth hP hQ gap β).toOperator =
      ((((multiplicity P Q : ℝ) * ∏ a, (1 + Real.exp (-(β * gap a)))) : ℂ)⁻¹) •
        (NormedSpace.exp ((-β : ℂ) • LinearMap.toContinuousLinearMap
          (nativeHamiltonian P Q gap))).toLinearMap := by
  rw [nativeGibbs, spectralGibbsDensity_normalized_exp (nativeHamiltonian P Q gap) _
    _ (nativeHamiltonian_on_basis P Q horth hP hQ gap), nativePartition_formula]
  simp only [Complex.ofReal_mul]

private theorem nativeProbability_formula (gap : κZ ⊕ κX → ℝ) (β : ℝ)
    (j : SyndromeIndex P Q) :
    gibbsProbability β (fun j : SyndromeIndex P Q => syndromeEnergy gap j.1) j =
      (multiplicity P Q : ℝ)⁻¹ * ∏ a, syndromeBitProbability (β * gap a) (j.1 a) := by
  simp_rw [← boltzmannBit_normalized]
  rw [gibbsProbability, nativePartition_formula, syndrome_exp_factor,
    Finset.prod_div_distrib, div_mul_eq_div_div, div_eq_mul_inv]
  ring

/-- The diagonal entries are the independent syndrome-bit probabilities
times the uniform logical distribution. -/
theorem nativeGibbs_independent_on_basis (gap : κZ ⊕ κX → ℝ) (β : ℝ)
    (j : SyndromeIndex P Q) :
    (nativeGibbs P Q horth hP hQ gap β).toOperator (syndromeBasis P Q horth hP hQ j) =
      ((((multiplicity P Q : ℝ)⁻¹ * ∏ a, syndromeBitProbability (β * gap a) (j.1 a)) : ℝ) : ℂ) •
        syndromeBasis P Q horth hP hQ j := by
  rw [nativeGibbs, spectralGibbsDensity_apply_basis, nativeProbability_formula]

/-- The diagonal input on the syndrome and logical labels before the
physical change of basis. -/
def thermalLabelInput (gap : κZ ⊕ κX → ℝ) (β : ℝ) :
    DensityOperator (EuclideanSpace ℂ (SyndromeIndex P Q)) :=
  spectralGibbsDensity (EuclideanSpace.basisFun _ ℂ)
    (fun j => syndromeEnergy gap j.1) β

theorem thermalLabelInput_independent (gap : κZ ⊕ κX → ℝ) (β : ℝ)
    (j : SyndromeIndex P Q) :
    (thermalLabelInput P Q gap β).toOperator (EuclideanSpace.basisFun _ ℂ j) =
      ((((multiplicity P Q : ℝ)⁻¹ * ∏ a, syndromeBitProbability (β * gap a) (j.1 a)) : ℝ) : ℂ) •
        EuclideanSpace.basisFun _ ℂ j := by
  rw [thermalLabelInput, spectralGibbsDensity_apply_basis, nativeProbability_formula]

/-- The syndrome basis map viewed as a Lean-QECert unitary transport. -/
def syndromeTransport :
    UnitaryTransport (EuclideanSpace ℂ (SyndromeIndex P Q)) (Qubit.QubitRegister ι) where
  toLinearEquiv := (syndromeUnitary P Q horth hP hQ).toLinearEquiv
  map_inner := (syndromeUnitary P Q horth hP hQ).inner_map_map

/-- The unitary applied to independent syndrome bits and a uniform
logical label prepares the Gibbs density operator. -/
theorem nativeGibbs_of_label_input (gap : κZ ⊕ κX → ℝ) (β : ℝ) :
    (syndromeTransport P Q horth hP hQ).conjDensity (thermalLabelInput P Q gap β) =
      nativeGibbs P Q horth hP hQ gap β := by
  apply DensityOperator.ext_toOperator
  apply (syndromeBasis P Q horth hP hQ).toBasis.ext
  intro j
  let U := syndromeTransport P Q horth hP hQ
  have hU : U.toLinearEquiv (EuclideanSpace.basisFun _ ℂ j) = syndromeBasis P Q horth hP hQ j := by
    simp [U, syndromeTransport, syndromeUnitary]
  change (U.conjDensity (thermalLabelInput P Q gap β)).toOperator (syndromeBasis P Q horth hP hQ j)
    = (nativeGibbs P Q horth hP hQ gap β).toOperator (syndromeBasis P Q horth hP hQ j)
  rw [UnitaryTransport.conjDensity_apply, ← hU, LinearEquiv.symm_apply_apply,
    thermalLabelInput_independent, map_smul, hU, nativeGibbs_independent_on_basis]

/-- The physical output obtained by transporting the diagonal input. -/
def prepareThermalLabels (gap : κZ ⊕ κX → ℝ) (β : ℝ) :
    DensityOperator (Qubit.QubitRegister ι) :=
  (syndromeTransport P Q horth hP hQ).conjDensity (thermalLabelInput P Q gap β)

theorem prepareThermalLabels_normalized_exp (gap : κZ ⊕ κX → ℝ) (β : ℝ) :
    let exponential := (NormedSpace.exp ((-β : ℂ) • LinearMap.toContinuousLinearMap
      (nativeHamiltonian P Q gap))).toLinearMap
    (prepareThermalLabels P Q horth hP hQ gap β).toOperator =
      ((LinearMap.trace ℂ (Qubit.QubitRegister ι) exponential).re : ℂ)⁻¹ • exponential := by
  dsimp only
  rw [prepareThermalLabels, nativeGibbs_of_label_input, nativeGibbs_normalized_exp,
    ← Complex.ofReal_mul, nativePartition_eq_trace P Q horth hP hQ]

end

end QLDPCEncoding
