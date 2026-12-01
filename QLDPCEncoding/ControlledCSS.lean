import QLDPCEncoding.SyndromeFlags

/-!
# Controlled CSS checks as two-qubit factors

One flag controls the factors on the support of a pure X or pure Z
check. The factor list contains one gate for each site of that support.
-/

namespace QLDPCEncoding

open QEC.Coding QEC.Coding.PauliSymplectic QEC.Semantics
open scoped TensorProduct

noncomputable section

section Control

variable {κ V : Type} [Fintype κ] [DecidableEq κ] [AddCommGroup V] [Module ℂ V]

theorem flagControlled_mul (a : κ) (S T : Module.End ℂ V) :
    flagControlled a (S * T) = flagControlled a S * flagControlled a T := by
  apply TensorProduct.ext
  apply (EuclideanSpace.basisFun (Bits κ) ℂ).toBasis.ext
  intro r
  apply LinearMap.ext
  intro v
  change flagControlled a (S * T) (ket κ r ⊗ₜ[ℂ] v) =
    flagControlled a S (flagControlled a T (ket κ r ⊗ₜ[ℂ] v))
  simp only [flagControlled_on_tmul, Module.End.mul_apply]
  by_cases h : r a = 0 <;> simp [h]

@[simp] theorem flagControlled_one (a : κ) : flagControlled a (1 : Module.End ℂ V) = 1 := by
  apply TensorProduct.ext
  apply (EuclideanSpace.basisFun (Bits κ) ℂ).toBasis.ext
  intro r
  apply LinearMap.ext
  intro v
  change flagControlled a 1 (ket κ r ⊗ₜ[ℂ] v) = ket κ r ⊗ₜ[ℂ] v
  rw [flagControlled_on_tmul]
  simp only [Module.End.one_apply, ite_self]

end Control

section CSS

variable {κ ι : Type} [Fintype κ] [DecidableEq κ] [Fintype ι] [DecidableEq ι]

private def cssSupportPauli (xType : Bool) (w : Bits ι) : Binary ι :=
  if xType then cssXCheck w else cssZCheck w

private theorem cssSupportPauli_zero (xType : Bool) : cssSupportPauli (ι := ι) xType 0 = binaryOne := by
  cases xType <;> simp [cssSupportPauli, binaryOne]

private theorem cssSupportPauli_add (xType : Bool) (u v : Bits ι) :
    cssSupportPauli xType (u + v) = binaryMul (cssSupportPauli xType u) (cssSupportPauli xType v) := by
  cases xType <;> simp [cssSupportPauli]

private theorem support_sum_singles (w : Bits ι) :
    (∑ p ∈ hammingSupport w, Pi.single p 1) = w := by
  classical
  rw [hammingSupport, Finset.sum_filter]
  calc
    _ = ∑ p, Pi.single p (w p) := by
      apply Finset.sum_congr rfl
      intro p _
      by_cases h : w p = 0
      · simp [h]
      · simp [zmod_two_eq_one_of_ne_zero h]
    _ = w := word_eq_sum_single w

private theorem flagControlled_factors (a : κ) (xType : Bool) (sites : List ι) :
    flagControlled a (toQubitOperator (cssSupportPauli xType ((sites.map fun p => Pi.single p 1).sum))) =
      (sites.map fun p => flagControlled a (toQubitOperator (cssSupportPauli xType (Pi.single p 1)))).prod := by
  induction sites with
  | nil => simp [cssSupportPauli_zero, toQubitOperator_one]
  | cons p sites ih =>
    rw [List.map_cons, List.sum_cons, cssSupportPauli_add, toQubitOperator_binaryMul, flagControlled_mul, ih]
    rfl

/-- The exact ordered product of the controlled single-site X gates. -/
theorem controlledXCheck_factors (a : κ) (w : Bits ι) :
    flagControlled a (toQubitOperator (cssXCheck w)) =
      ((hammingSupport w).toList.map fun p => flagControlled a (toQubitOperator (cssXCheck (Pi.single p 1)))).prod := by
  have hs := List.sum_toFinset (fun p : ι => Pi.single p (1 : Bit)) (hammingSupport w).nodup_toList
  rw [Finset.toList_toFinset, support_sum_singles] at hs
  have h := flagControlled_factors a true (hammingSupport w).toList
  rw [← hs] at h
  exact h

/-- The exact ordered product of the controlled single-site Z gates. -/
theorem controlledZCheck_factors (a : κ) (w : Bits ι) :
    flagControlled a (toQubitOperator (cssZCheck w)) =
      ((hammingSupport w).toList.map fun p => flagControlled a (toQubitOperator (cssZCheck (Pi.single p 1)))).prod := by
  have hs := List.sum_toFinset (fun p : ι => Pi.single p (1 : Bit)) (hammingSupport w).nodup_toList
  rw [Finset.toList_toFinset, support_sum_singles] at hs
  have h := flagControlled_factors a false (hammingSupport w).toList
  rw [← hs] at h
  exact h

end CSS

end

end QLDPCEncoding
