import QLDPCEncoding.NativeCoherentSyndromes
import QLDPCEncoding.NativeGibbs

/-!
# Gibbs preparation on the actual input wires

The input is a product of diagonal one-qubit states. The logical gap is
zero and the native check flags keep their prescribed excitation gaps.
Transport by the coherent syndrome unitary gives the physical Gibbs state.
-/

namespace QLDPCEncoding

open QEC.Coding QEC.Coding.PauliSymplectic QEC.Semantics QEC.Semantics.Davies QEC.Semantics.ThermalEncoding

noncomputable section

set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 100000

variable {A B C D E F G : Type} [Group G]
  [Fintype A] [Fintype B] [Fintype C] [Fintype D] [Fintype E] [Fintype F] [Fintype G]
  [DecidableEq A] [DecidableEq B] [DecidableEq C] [DecidableEq D] [DecidableEq E] [DecidableEq F]
  [DecidableEq G]
variable {L : PairedLabels A G} {R : PairedLabels B G} {H : Matrix C A Bit} {J : Matrix D B Bit}
variable (P : SystematicNativePivot L H) (Q : SystematicNativePivot R.reverseTranslations J)
variable (KA : Module.Basis E Bit (LinearMap.ker H.mulVecLin))
  (KB : Module.Basis F Bit (LinearMap.ker J.mulVecLin))

local instance nativeCoherentGibbsFreeFintype : Fintype (SystematicFreeSites P Q) := Fintype.ofFinite _

local instance nativeCoherentGibbsFreeDecidableEq : DecidableEq (SystematicFreeSites P Q) :=
  inferInstanceAs (DecidableEq {p : Face A B G // p ∉ systematicXSites P Q ∪ systematicZSites P Q})

local notation "Σs" => NativeSyndromeSites E D C F G
local notation "Λ" => SystematicFreeSites P Q
local notation "ℋ" => Qubit.QubitRegister (Face A B G)
local notation "Hz" => nativeZChecks L R H J KA
local notation "Hx" => nativeXChecks L R H J KB

/-- Assign zero excitation energy to the logical sites. -/
def thermalInputGaps (gap : Σs → ℝ) : Σs ⊕ Λ → ℝ := Sum.elim gap fun _ => 0

theorem syndromeEnergy_thermalInputGaps (gap : Σs → ℝ) (w : Bits (Σs ⊕ Λ)) :
    syndromeEnergy (thermalInputGaps P Q gap) w = syndromeEnergy gap (w ∘ Sum.inl) := by
  rw [syndromeEnergy, Fintype.sum_sum_type, syndromeEnergy]
  simp only [thermalInputGaps, Sum.elim_inl, Sum.elim_inr, ite_self, Finset.sum_const_zero, add_zero,
    Function.comp_apply]

def coherentThermalInput (gap : Σs → ℝ) (β : ℝ) : DensityOperator (Qubit.QubitRegister (Σs ⊕ Λ)) :=
  spectralGibbsDensity (EuclideanSpace.basisFun (Qubit.Bitstring (Σs ⊕ Λ)) ℂ)
    (syndromeEnergy (thermalInputGaps P Q gap)) β

/-- The probability of any input word is the product of its site probabilities. -/
theorem coherentThermalInput_on_ket (gap : Σs → ℝ) (β : ℝ) (w : Bits (Σs ⊕ Λ)) :
    (coherentThermalInput P Q gap β).toOperator (ket (Σs ⊕ Λ) w) =
      ((∏ a, syndromeBitProbability (β * thermalInputGaps P Q gap a) (w a) : ℝ) : ℂ) •
        ket (Σs ⊕ Λ) w := by
  let b := EuclideanSpace.basisFun (Qubit.Bitstring (Σs ⊕ Λ)) ℂ
  let e : Qubit.Bitstring (Σs ⊕ Λ) → ℝ := syndromeEnergy (thermalInputGaps P Q gap)
  calc
    _ = ((gibbsProbability β e w : ℝ) : ℂ) • ket (Σs ⊕ Λ) w :=
      spectralGibbsDensity_apply_basis b e β w
    _ = _ := congrArg (fun p : ℝ => (p : ℂ) • ket (Σs ⊕ Λ) w)
      (gibbsProbability_syndromeEnergy (thermalInputGaps P Q gap) β w)

theorem coherentThermalInput_logical_probability (gap : Σs → ℝ) (β : ℝ) (i : Λ) (b : Bit) :
    syndromeBitProbability (β * thermalInputGaps P Q gap (Sum.inr i)) b = 1 / 2 := by
  by_cases h : b = 0 <;> norm_num [thermalInputGaps, syndromeBitProbability, violationProbability, h]

def nativeCoherentTransport : UnitaryTransport (Qubit.QubitRegister (Σs ⊕ Λ)) ℋ where
  toLinearEquiv := (nativeSyndromeUnitary P Q KA KB).toLinearEquiv
  map_inner := (nativeSyndromeUnitary P Q KA KB).inner_map_map

def coherentThermalOutput (gap : Σs → ℝ) (β : ℝ) : DensityOperator ℋ :=
  (nativeCoherentTransport P Q KA KB).conjDensity (coherentThermalInput P Q gap β)

/-- The written and erased syndrome unitary prepares the exact Gibbs operator. -/
theorem coherentThermalOutput_normalized_exp (gap : Σs → ℝ) (β : ℝ) :
    let exponential := (NormedSpace.exp ((-β : ℂ) • LinearMap.toContinuousLinearMap
      (nativeHamiltonian Hz Hx gap))).toLinearMap
    (coherentThermalOutput P Q KA KB gap β).toOperator =
      ((LinearMap.trace ℂ ℋ exponential).re : ℂ)⁻¹ • exponential := by
  dsimp only
  let b := EuclideanSpace.basisFun (Qubit.Bitstring (Σs ⊕ Λ)) ℂ
  let U := nativeCoherentTransport P Q KA KB
  let e : Qubit.Bitstring (Σs ⊕ Λ) → ℝ := syndromeEnergy (thermalInputGaps P Q gap)
  let exponential := (NormedSpace.exp ((-β : ℂ) • LinearMap.toContinuousLinearMap
    (nativeHamiltonian Hz Hx gap))).toLinearMap
  have he (w : Qubit.Bitstring (Σs ⊕ Λ)) :
      nativeHamiltonian Hz Hx gap ((b.map U.toLinearIsometryEquiv) w) =
        (e w : ℂ) • (b.map U.toLinearIsometryEquiv) w := by
    let v := toQubitOperator (nativeSyndromeWritePauli P Q KA KB (w ∘ Sum.inl))
      (systematicEncode P Q (ket Λ (w ∘ Sum.inr)))
    have hv : (b.map U.toLinearIsometryEquiv) w = v := nativeSyndromeUnitary_on_ket P Q KA KB w
    have hs : e w = syndromeEnergy gap (w ∘ Sum.inl) := syndromeEnergy_thermalInputGaps P Q gap w
    calc
      _ = nativeHamiltonian Hz Hx gap v := congrArg (nativeHamiltonian Hz Hx gap) hv
      _ = (syndromeEnergy gap (w ∘ Sum.inl) : ℂ) • v :=
        nativeHamiltonian_on_sector Hz Hx gap (w ∘ Sum.inl) _
          (nativeSyndromeWrite_on_check P Q KA KB (w ∘ Sum.inl) (ket Λ (w ∘ Sum.inr)))
      _ = _ := congrArg₂ (fun (x : ℝ) (u : ℋ) => (x : ℂ) • u) hs.symm hv.symm
  have ht := congrArg Complex.re (gibbsPartitionFunction_eq_trace_exp (nativeHamiltonian Hz Hx gap)
    (b.map U.toLinearIsometryEquiv) e he β)
  rw [Complex.ofReal_re] at ht
  change (U.conjDensity (spectralGibbsDensity b e β)).toOperator =
    ((LinearMap.trace ℂ ℋ exponential).re : ℂ)⁻¹ • exponential
  calc
    _ = (spectralGibbsDensity (b.map U.toLinearIsometryEquiv) e β).toOperator :=
      congrArg DensityOperator.toOperator (spectralGibbsDensity_map U b e β).symm
    _ = ((gibbsPartitionFunction β e : ℝ) : ℂ)⁻¹ • exponential :=
      spectralGibbsDensity_normalized_exp _ _ _ he β
    _ = _ := congrArg (fun t : ℝ => (t : ℂ)⁻¹ • exponential) ht

end

end QLDPCEncoding
