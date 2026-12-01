import QLDPCEncoding.NativeSyndromeLifts
import QLDPCEncoding.SyndromeDiagonalization

/-!
# Exact sign of the syndrome-writing Pauli

The endpoint lifts determine the X and Z supports. Applying Z after X
uses the actual ordered product of the two positive Pauli operators.
-/

namespace QLDPCEncoding

open QEC.Coding QEC.Coding.CSSGibbs QEC.Coding.PauliSymplectic QEC.Semantics

noncomputable section

section PauliSign

variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem check_on_pauli_of_fixed (M E : Binary ι) (ψ : Qubit.QubitRegister ι)
    (h : toQubitOperator M ψ = ψ) :
    toQubitOperator M (toQubitOperator E ψ) =
      binaryPhaseScalar (stabilizerSyndromeBit M E) • toQubitOperator E ψ := by
  have hmul : toQubitOperator M * toQubitOperator E =
      binaryPhaseScalar (stabilizerSyndromeBit M E) • (toQubitOperator E * toQubitOperator M) := by
    by_cases hz : stabilizerSyndromeBit M E = 0
    · simpa only [hz, binaryPhaseScalar_zero, one_smul] using
        (toQubitOperator_commute_of_stabilizerSyndromeBit_eq_zero M E hz).symm
    · have ho := zmod_two_eq_one_of_ne_zero hz
      rw [ho, binaryPhaseScalar_one, neg_one_smul,
        toQubitOperator_anticommute_of_stabilizerSyndromeBit_eq_one M E ho, neg_neg]
  have he := DFunLike.congr_fun hmul ψ
  simpa only [Module.End.mul_apply, LinearMap.smul_apply, h] using he

end PauliSign

variable {A B C D E F G : Type} [Group G]
  [Fintype A] [Fintype B] [Fintype C] [Fintype D] [Fintype E] [Fintype F] [Fintype G]
  [DecidableEq A] [DecidableEq B] [DecidableEq C] [DecidableEq D] [DecidableEq E] [DecidableEq F]
  [DecidableEq G]
variable {L : PairedLabels A G} {R : PairedLabels B G} {H : Matrix C A Bit} {J : Matrix D B Bit}
variable (P : SystematicNativePivot L H) (Q : SystematicNativePivot R.reverseTranslations J)
variable (KA : Module.Basis E Bit (LinearMap.ker H.mulVecLin))
  (KB : Module.Basis F Bit (LinearMap.ker J.mulVecLin))

abbrev NativeSyndromeSites (E D C F G : Type) := (Bool × Face E D G) ⊕ (Bool × Face C F G)

abbrev SystematicFreeSites := FreeSites (systematicXSites P Q) (systematicZSites P Q)

local instance nativeSyndromeWriteFreeFintype {ι : Type} [Finite ι] (S T : Set ι) :
    Fintype (FreeSites S T) := Fintype.ofFinite _

/-- The ordered Pauli `Z(eZ) X(eX)` for the paper's endpoint lifts. -/
def nativeSyndromeWritePauli (s : Bits (NativeSyndromeSites E D C F G)) : Binary (Face A B G) :=
  binaryMul (cssZCheck (nativeXSyndromeLift (R := R) P KB (s ∘ Sum.inr)))
    (cssXCheck (nativeZSyndromeLift (L := L) Q KA (s ∘ Sum.inl)))

theorem nativeSyndromeWritePauli_syndrome (s : Bits (NativeSyndromeSites E D C F G)) :
    stabilizerSyndrome (binaryCSSParityCheckGenerators (nativeZChecks L R H J KA)
      (nativeXChecks L R H J KB)) (nativeSyndromeWritePauli P Q KA KB s) = s := by
  rw [binaryCSSSyndrome_eq_classicalSyndromes _ _ (nativeChecks_orthogonal L R H J KA KB)]
  simp only [nativeSyndromeWritePauli, binaryMul, cssZCheck, cssXCheck, zero_add, add_zero]
  have hz := DFunLike.congr_fun (nativeZChecks_comp_syndromeLift (L := L) Q KA) (s ∘ Sum.inl)
  have hx := DFunLike.congr_fun (nativeXChecks_comp_syndromeLift (R := R) P KB) (s ∘ Sum.inr)
  rw [LinearMap.comp_apply, LinearMap.id_apply] at hz hx
  rw [hz, hx]
  funext a
  cases a <;> rfl

theorem systematicEncode_fixed_nativeCheck (ψ : Qubit.QubitRegister (SystematicFreeSites P Q))
    (a : NativeSyndromeSites E D C F G) :
    toQubitOperator (binaryCSSParityCheckGenerators (nativeZChecks L R H J KA) (nativeXChecks L R H J KB) a)
      (systematicEncode P Q ψ) = systematicEncode P Q ψ := by
  have hm : systematicEncode P Q ψ ∈ LinearMap.range (systematicEncode P Q).toLinearMap :=
    LinearMap.mem_range_self _ ψ
  rw [systematicEncode_range P Q KA KB] at hm
  change systematicEncode P Q ψ ∈ (binaryStabilizerCommonFixedQuantumCode
    (binaryCSSCheckSet (parityCheckRowCode (nativeXChecks L R H J KB))
      (parityCheckRowCode (nativeZChecks L R H J KA)))).carrier at hm
  exact (mem_binaryStabilizerCommonFixedQuantumCode_carrier _ _).mp hm _
    (binaryCSSParityCheckGenerator_mem_checkSet _ _ a)

/-- The lift gives the prescribed eigenvalues on every encoded logical state. -/
theorem nativeSyndromeWrite_on_check (s : Bits (NativeSyndromeSites E D C F G))
    (ψ : Qubit.QubitRegister (SystematicFreeSites P Q)) (a : NativeSyndromeSites E D C F G) :
    let S := toQubitOperator (binaryCSSParityCheckGenerators (nativeZChecks L R H J KA) (nativeXChecks L R H J KB) a)
    let Eop := toQubitOperator (nativeSyndromeWritePauli P Q KA KB s)
    S (Eop (systematicEncode P Q ψ)) = binaryPhaseScalar (s a) • Eop (systematicEncode P Q ψ) := by
  dsimp only
  rw [check_on_pauli_of_fixed _ _ _ (systematicEncode_fixed_nativeCheck P Q KA KB ψ a)]
  exact congrArg (fun b : Bit => binaryPhaseScalar b •
    toQubitOperator (nativeSyndromeWritePauli P Q KA KB s) (systematicEncode P Q ψ))
    (congrFun (nativeSyndromeWritePauli_syndrome P Q KA KB s) a)

end

end QLDPCEncoding
