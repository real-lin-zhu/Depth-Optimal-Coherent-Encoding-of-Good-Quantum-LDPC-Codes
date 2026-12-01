import QEC.Semantics.ErrorCorrection.ReferenceDecoupling

/-!
# Projectors onto finite orthonormal families

The rank-one formula gives both the capture probability of a ray and
the trace pairing with a density operator.
-/

namespace QLDPCEncoding

open QEC.Semantics

noncomputable section

variable {H J : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteQuantumSystem H] [Fintype J]

def finiteRayProjector (v : J → H) : Operator H :=
  ∑ j, (InnerProductSpace.rankOne ℂ (v j) (v j)).toLinearMap

theorem finiteRayProjector_apply (v : J → H) (ψ : H) :
    finiteRayProjector v ψ = ∑ j, inner ℂ (v j) ψ • v j := by
  simp only [finiteRayProjector, LinearMap.sum_apply]
  rfl

theorem finiteRayProjector_on_ray (v : J → H) (hv : Orthonormal ℂ v) (i : J) :
    finiteRayProjector v (v i) = v i := by
  classical
  rw [finiteRayProjector_apply, Finset.sum_eq_single i]
  · rw [orthonormal_iff_ite.mp hv, if_pos rfl, one_smul]
  · intro j _ hj
    rw [orthonormal_iff_ite.mp hv, if_neg hj, zero_smul]
  · simp

theorem finiteRayProjector_isStarProjection (v : J → H) (hv : Orthonormal ℂ v) :
    IsStarProjection (finiteRayProjector v) := by
  rw [isStarProjection_iff']
  constructor
  · ext ψ
    simp only [Module.End.mul_apply, finiteRayProjector_apply v ψ, map_sum, map_smul, finiteRayProjector_on_ray v hv]
  · unfold finiteRayProjector
    rw [star_sum]
    apply Finset.sum_congr rfl
    intro j _
    change LinearMap.adjoint (InnerProductSpace.rankOne ℂ (v j) (v j)).toLinearMap = _
    exact congrArg ContinuousLinearMap.toLinearMap (InnerProductSpace.adjoint_rankOne (v j) (v j))

theorem trace_finiteRayProjector (v : J → H) (A : Operator H) :
    LinearMap.trace ℂ H (finiteRayProjector v * A) = ∑ j, inner ℂ (v j) (A (v j)) := by
  rw [finiteRayProjector, Finset.sum_mul, map_sum]
  exact Finset.sum_congr rfl fun j _ => QuditSubsystem.trace_rankOne_comp A (v j) (v j)

theorem finiteRayProjector_born_nonneg (v : J → H) (ψ : H) :
    0 ≤ (inner ℂ ψ (finiteRayProjector v ψ)).re := by
  rw [finiteRayProjector_apply, inner_sum, Complex.re_sum]
  apply Finset.sum_nonneg
  intro j _
  have h : inner ℂ ψ (v j) = (starRingEnd ℂ) (inner ℂ (v j) ψ) := (inner_conj_symm _ _).symm
  rw [inner_smul_right, h, Complex.mul_conj, Complex.ofReal_re]
  exact Complex.normSq_nonneg _

end

end QLDPCEncoding
