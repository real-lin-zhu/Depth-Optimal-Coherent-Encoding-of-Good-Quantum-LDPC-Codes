import QEC.Semantics.Core.OperatorTraceNorm
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Block operators on a system and a finite reference
-/

namespace QLDPCEncoding

open QEC.Semantics

noncomputable section

/-- The orthogonal sum of one system space for each reference basis vector. -/
abbrev ReferenceRegister (ι H : Type) := PiLp 2 (fun _ : ι => H)

variable {ι H K : Type} [Fintype ι]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteQuantumSystem H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [FiniteQuantumSystem K]

/-- An operator applied to each reference component. -/
def onReference (A : H →ₗ[ℂ] K) : ReferenceRegister ι H →ₗ[ℂ] ReferenceRegister ι K where
  toFun x := WithLp.toLp 2 (fun i => A (x i))
  map_add' x y := PiLp.ext fun i => A.map_add (x i) (y i)
  map_smul' a x := PiLp.ext fun i => A.map_smul a (x i)

omit [Fintype ι] [FiniteQuantumSystem H] [FiniteQuantumSystem K] in
@[simp] theorem onReference_apply (A : H →ₗ[ℂ] K) (x : ReferenceRegister ι H) (i : ι) :
    onReference A x i = A (x i) := rfl

@[simp] theorem onReference_adjoint (A : H →ₗ[ℂ] K) :
    LinearMap.adjoint (onReference (ι := ι) A) = onReference (LinearMap.adjoint A) := by
  symm
  apply (LinearMap.eq_adjoint_iff _ _).mpr
  intro x y
  simp only [PiLp.inner_apply, onReference_apply, LinearMap.adjoint_inner_left]

/-- Acting independently on the reference components preserves the ordinary
operator-norm upper bound. -/
theorem onReference_norm_le (A : Operator H) : operatorNorm (onReference (ι := ι) A) ≤ operatorNorm A := by
  apply ContinuousLinearMap.opNorm_le_bound _ (operatorNorm_nonneg A)
  intro x
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (operatorNorm_nonneg A) (norm_nonneg x))).mp
  change ‖onReference A x‖ ^ 2 ≤ (operatorNorm A * ‖x‖) ^ 2
  rw [PiLp.norm_sq_eq_of_L2, mul_pow, PiLp.norm_sq_eq_of_L2, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  rw [onReference_apply, ← mul_pow]
  exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (operatorNorm_nonneg A) (norm_nonneg (x i)))).mpr
    ((LinearMap.toContinuousLinearMap A).le_opNorm (x i))

/-- Realize the reference block matrix as an operator on the orthogonal sum. -/
def operatorOfBlocks (m : ℕ) : OperatorMatrix m H →ₗ[ℂ] Operator (ReferenceRegister (Fin m) H) where
  toFun M :=
    { toFun := fun x => WithLp.toLp 2 (fun i => ∑ j, M i j (x j))
      map_add' := fun x y => PiLp.ext fun i => by simp [Finset.sum_add_distrib]
      map_smul' := fun a x => PiLp.ext fun i => by simp [Finset.smul_sum] }
  map_add' M N := by
    apply LinearMap.ext
    intro x
    apply PiLp.ext
    intro i
    change (∑ j, (M i j + N i j) (x j)) = (∑ j, M i j (x j)) + ∑ j, N i j (x j)
    simp only [LinearMap.add_apply, Finset.sum_add_distrib]
  map_smul' a M := by
    apply LinearMap.ext
    intro x
    apply PiLp.ext
    intro i
    change (∑ j, (a • M i j) (x j)) = a • ∑ j, M i j (x j)
    simp only [LinearMap.smul_apply, Finset.smul_sum]

@[simp] theorem operatorOfBlocks_apply {m : ℕ} (M : OperatorMatrix m H)
    (x : ReferenceRegister (Fin m) H) (i : Fin m) :
    operatorOfBlocks m M x i = ∑ j, M i j (x j) := rfl

private def referenceInjection {m : ℕ} (i : Fin m) : H →ₗ[ℂ] ReferenceRegister (Fin m) H where
  toFun := fun x => PiLp.single (β := fun _ : Fin m => H) 2 i x
  map_add' _ _ := PiLp.single_add 2 i
  map_smul' a x := PiLp.ext fun j => by
    change (PiLp.single 2 i (a • x) : ReferenceRegister (Fin m) H) j =
      a • (PiLp.single 2 i x : ReferenceRegister (Fin m) H) j
    by_cases h : j = i
    · subst j
      simp only [PiLp.single_eq_same]
    · simp only [PiLp.single_eq_of_ne 2 h, smul_zero]

/-- Every operator on the system and reference is represented by its blocks. -/
theorem operatorOfBlocks_surjective (m : ℕ) :
    Function.Surjective (operatorOfBlocks (H := H) m) := by
  intro A
  let M : OperatorMatrix m H := fun i j => (PiLp.projₗ 2 _ i).comp (A.comp (referenceInjection j))
  refine ⟨M, ?_⟩
  apply LinearMap.ext
  intro x
  have hx : (∑ j : Fin m, referenceInjection j (x j)) = x := by
    apply PiLp.ext
    intro i
    let p : ReferenceRegister (Fin m) H →ₗ[ℂ] H := PiLp.projₗ 2 _ i
    change p (∑ j : Fin m, referenceInjection j (x j)) = x i
    rw [map_sum p]
    change (∑ j : Fin m, PiLp.single 2 j (x j) i) = x i
    rw [Finset.sum_eq_single i (fun j _ hj => PiLp.single_eq_of_ne' 2 hj _) (by simp), PiLp.single_eq_same]
  apply PiLp.ext
  intro i
  rw [operatorOfBlocks_apply]
  let p : ReferenceRegister (Fin m) H →ₗ[ℂ] H := PiLp.projₗ 2 _ i
  change (∑ j, p (A (referenceInjection j (x j)))) = p (A x)
  rw [← map_sum p, ← map_sum A, hx]

/-- Blockwise conjugation is conjugation by the identity on the reference
and the chosen map on the system. -/
theorem operatorOfBlocks_map_conjugation {m : ℕ} (A : H →ₗ[ℂ] K) (M : OperatorMatrix m H) :
    operatorOfBlocks m (fun i j => A.comp ((M i j).comp (LinearMap.adjoint A))) =
      (onReference A).comp ((operatorOfBlocks m M).comp (LinearMap.adjoint (onReference A))) := by
  rw [onReference_adjoint]
  apply LinearMap.ext
  intro x
  apply PiLp.ext
  intro i
  change (∑ j, A (M i j (A.adjoint (x j)))) = A (∑ j, M i j (A.adjoint (x j)))
  rw [map_sum]

end

end QLDPCEncoding
