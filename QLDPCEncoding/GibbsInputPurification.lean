import QLDPCEncoding.NativeGibbs
import QLDPCEncoding.CircuitReference
import QEC.Semantics.Entropy.Purification

/-!
# Product Gibbs inputs from local rotations and discarding

The square roots of the single-site probabilities are the rotation
amplitudes. Copying each source bit with one CNOT gives the diagonal
input density after tracing out the copies.
-/

namespace QLDPCEncoding

open QEC.Semantics QEC.Semantics.DensityOperator QEC.Semantics.ThermalEncoding
open scoped TensorProduct

noncomputable section

theorem syndromeBitProbability_nonneg (t : ℝ) (b : Bit) : 0 ≤ syndromeBitProbability t b := by
  have hp := Real.exp_nonneg t
  unfold syndromeBitProbability violationProbability
  split
  · exact sub_nonneg.mpr (inv_le_one_of_one_le₀ (by linarith))
  · positivity

/-- A real rotation whose first column prepares the required pure qubit. -/
def gibbsRotation (t : ℝ) : Matrix Bit Bit ℂ :=
  Matrix.of fun y x => if x = 0 then (Real.sqrt (syndromeBitProbability t y) : ℂ)
    else if y = 0 then -(Real.sqrt (syndromeBitProbability t 1) : ℂ)
    else (Real.sqrt (syndromeBitProbability t 0) : ℂ)

theorem gibbsRotation_unitary (t : ℝ) : gibbsRotation t ∈ unitary (Matrix Bit Bit ℂ) := by
  let a : ℂ := Real.sqrt (syndromeBitProbability t 0)
  let b : ℂ := Real.sqrt (syndromeBitProbability t 1)
  have hnorm : a * a + b * b = 1 := by
    simp only [a, b, ← Complex.ofReal_mul, ← Complex.ofReal_add,
      Real.mul_self_sqrt (syndromeBitProbability_nonneg t 0),
      Real.mul_self_sqrt (syndromeBitProbability_nonneg t 1)]
    simp [syndromeBitProbability]
  have ha : (starRingEnd ℂ) a = a := Complex.conj_ofReal _
  have hb : (starRingEnd ℂ) b = b := Complex.conj_ofReal _
  have h00 : gibbsRotation t 0 0 = a := by simp [gibbsRotation, a]
  have h01 : gibbsRotation t 0 1 = -b := by simp [gibbsRotation, b]
  have h10 : gibbsRotation t 1 0 = b := by simp [gibbsRotation, b]
  have h11 : gibbsRotation t 1 1 = a := by simp [gibbsRotation, a]
  have hbits : ∀ i : Bit, i = 0 ∨ i = 1 := by decide
  have hset : (Finset.univ : Finset Bit) = {0, 1} := by decide
  constructor <;> ext i j
  all_goals
    rcases hbits i with rfl | rfl <;> rcases hbits j with rfl | rfl <;>
      simp [Matrix.mul_apply, Matrix.star_apply, hset, h00, h01, h10, h11, ha, hb] <;>
      first | exact hnorm | simpa only [add_comm] using hnorm | ring

variable {ι : Type} [Fintype ι] [DecidableEq ι]

local notation "Reg" => Qubit.QubitRegister ι
local notation "RegPair" => CompositeSystem Reg Reg

def gibbsWordProbability (gap : ι → ℝ) (β : ℝ) (w : Bits ι) : ℝ :=
  ∏ i, syndromeBitProbability (β * gap i) (w i)

private theorem gibbsWordProbability_nonneg (gap : ι → ℝ) (β : ℝ) (w : Bits ι) :
    0 ≤ gibbsWordProbability gap β w :=
  Finset.prod_nonneg fun i _ => syndromeBitProbability_nonneg (β * gap i) (w i)

private def gibbsAmplitude (gap : ι → ℝ) (β : ℝ) (w : Bits ι) : ℂ :=
  Real.sqrt (gibbsWordProbability gap β w)

private theorem gibbsAmplitude_product (gap : ι → ℝ) (β : ℝ) (w : Bits ι) :
    gibbsAmplitude gap β w = ∏ i, (Real.sqrt (syndromeBitProbability (β * gap i) (w i)) : ℂ) := by
  rw [gibbsAmplitude, gibbsWordProbability,
    Real.sqrt_prod Finset.univ (fun i _ => syndromeBitProbability_nonneg (β * gap i) (w i)), Complex.ofReal_prod]

private def gibbsRotationMatrix (gap : ι → ℝ) (β : ℝ) : Matrix (Bits ι) (Bits ι) ℂ :=
  Matrix.of fun y x => ∏ i, gibbsRotation (β * gap i) (y i) (x i)

/-- The product of the one-qubit rotations on disjoint source wires. -/
def gibbsRotationLayer (gap : ι → ℝ) (β : ℝ) : Module.End ℂ Reg :=
  Matrix.toLpLin 2 2 (gibbsRotationMatrix gap β)

theorem gibbsRotationLayer_on_zero (gap : ι → ℝ) (β : ℝ) :
    gibbsRotationLayer gap β (ket ι 0) = ∑ w : Bits ι, gibbsAmplitude gap β w • ket ι w := by
  let b := EuclideanSpace.basisFun (Bits ι) ℂ
  have h (w : Bits ι) : (gibbsRotationLayer gap β (ket ι 0)) w = gibbsAmplitude gap β w := by
    change ((gibbsRotationMatrix gap β).mulVec (b 0).ofLp) w = _
    have hk : (b 0).ofLp = Pi.single (0 : Bits ι) 1 := by simp [b, EuclideanSpace.basisFun_apply]
    rw [hk, Matrix.mulVec_single_one, gibbsAmplitude_product]
    simp [gibbsRotationMatrix, gibbsRotation]
  let v : EuclideanSpace ℂ (Bits ι) := gibbsRotationLayer gap β (ket ι 0)
  change v = _
  conv_lhs => rw [← b.sum_repr' v]
  apply Finset.sum_congr rfl
  intro w _
  have hi : inner ℂ (b w) v = v w := (b.repr_apply_apply v w).symm
  exact congrArg (fun c : ℂ => c • ket ι w) (hi.trans (h w))

private def gibbsCopyPlacement : GatePlacement ι ι (ι ⊕ ι) :=
  ⟨⟨Sum.inl, Sum.inl_injective⟩, ⟨Sum.inr, Sum.inr_injective⟩, fun _ _ => Sum.inl_ne_inr⟩

/-- One disjoint layer of CNOTs copies source bits to initially zero wires. -/
def gibbsCopyLayer : List (CNOT (ι ⊕ ι)) := gibbsCopyPlacement.emit (Matching.ofEquiv (Equiv.refl ι))

theorem gibbsCopyLayer_resources : CNOT.ValidLayers [gibbsCopyLayer (ι := ι)] ∧
    (gibbsCopyLayer (ι := ι)).length = Fintype.card ι := by
  refine ⟨?_, by simp [gibbsCopyLayer]⟩
  intro layer hl
  simp only [List.mem_singleton] at hl
  subst layer
  exact List.Pairwise.imp_of_mem (fun ha hb hn => gibbsCopyPlacement.emitted_gates_disjoint _ ha hb hn)
    (gibbsCopyPlacement.emit_nodup _)

theorem gibbsCopyLayer_run (w : Bits ι) :
    CNOT.run gibbsCopyLayer (Sum.elim w 0) = Sum.elim w w := by
  funext a
  cases a with
  | inl i =>
    exact gibbsCopyPlacement.run_emit_off_target _ _ _ (fun _ => Sum.inr_ne_inl)
  | inr i =>
    have h := gibbsCopyPlacement.run_emit_target (Matching.ofEquiv (Equiv.refl ι)) (Sum.elim w 0) i
    simpa only [gibbsCopyLayer, gibbsCopyPlacement, Function.Embedding.coeFn_mk, Sum.elim_inr,
      Pi.zero_apply, zero_add, Matching.linear_ofEquiv, Equiv.refl_symm, Equiv.refl_apply, Function.comp_apply,
      Sum.elim_inl] using h

private def copiedGibbsInput (gap : ι → ℝ) (β : ℝ) : RegPair :=
  ∑ w : Bits ι, (gibbsAmplitude gap β w • ket ι w) ⊗ₜ[ℂ] ket ι w

private def addCopyRegister : Reg →ₗ[ℂ] Qubit.QubitRegister (ι ⊕ ι) :=
  (EuclideanSpace.basisFun (Bits ι) ℂ).toBasis.constr ℂ fun w => ket (ι ⊕ ι) (Sum.elim w 0)

private def splitCopyRegister : Qubit.QubitRegister (ι ⊕ ι) →ₗ[ℂ] RegPair :=
  (EuclideanSpace.basisFun (Bits (ι ⊕ ι)) ℂ).toBasis.constr ℂ fun w =>
    ket ι (w ∘ Sum.inl) ⊗ₜ[ℂ] ket ι (w ∘ Sum.inr)

def gibbsInputPurification (gap : ι → ℝ) (β : ℝ) : RegPair :=
  splitCopyRegister ((coherent (CNOT.runPermutation gibbsCopyLayer))
    (addCopyRegister (gibbsRotationLayer gap β (ket ι 0))))

private theorem gibbsInputPurification_eq (gap : ι → ℝ) (β : ℝ) :
    gibbsInputPurification gap β = copiedGibbsInput gap β := by
  have hpad (w : Bits ι) : addCopyRegister (ket ι w) = ket (ι ⊕ ι) (Sum.elim w 0) :=
    Module.Basis.constr_basis (EuclideanSpace.basisFun (Bits ι) ℂ).toBasis ℂ _ w
  have hsplit (w : Bits ι) : splitCopyRegister (ket (ι ⊕ ι) (Sum.elim w w)) = ket ι w ⊗ₜ[ℂ] ket ι w :=
    Module.Basis.constr_basis (EuclideanSpace.basisFun (Bits (ι ⊕ ι)) ℂ).toBasis ℂ _ (Sum.elim w w)
  have hcopy (w : Bits ι) : coherent (CNOT.runPermutation gibbsCopyLayer) (ket (ι ⊕ ι) (Sum.elim w 0)) =
      ket (ι ⊕ ι) (Sum.elim w w) :=
    (coherent_apply_ket _ _).trans (congrArg (ket (ι ⊕ ι)) (gibbsCopyLayer_run w))
  unfold gibbsInputPurification copiedGibbsInput
  rw [gibbsRotationLayer_on_zero]
  simp only [map_sum, map_smul, hpad, hcopy, hsplit, TensorProduct.smul_tmul']

/-- Discarding the copied sites gives the diagonal Gibbs input on the
remaining sites, with each qubit prepared by its own rotation. -/
theorem gibbsInputPurification_discard (gap : ι → ℝ) (β : ℝ) :
    partialTraceRightRaw Reg Reg ((InnerProductSpace.rankOne ℂ (gibbsInputPurification gap β)
      (gibbsInputPurification gap β)).toLinearMap) =
      (spectralGibbsDensity (EuclideanSpace.basisFun (Qubit.Bitstring ι) ℂ) (syndromeEnergy gap) β).toOperator := by
  rw [gibbsInputPurification_eq, copiedGibbsInput, rankOne_sum_sum]
  simp only [map_sum]
  simp_rw [QuditSubsystem.partialTraceRightRaw_rankOne_tmul]
  let b := EuclideanSpace.basisFun (Qubit.Bitstring ι) ℂ
  let k := EuclideanSpace.basisFun (Bits ι) ℂ
  have hdiag (w : Bits ι) :
      (∑ v : Bits ι, (inner ℂ (ket ι v) (ket ι w)) •
        (InnerProductSpace.rankOne ℂ (gibbsAmplitude gap β w • ket ι w) (gibbsAmplitude gap β v • ket ι v)).toLinearMap) =
      (InnerProductSpace.rankOne ℂ (gibbsAmplitude gap β w • ket ι w) (gibbsAmplitude gap β w • ket ι w)).toLinearMap := by
    rw [Finset.sum_eq_single w]
    · change inner ℂ (k w) (k w) • _ = _
      rw [k.inner_eq_ite, if_pos rfl, one_smul]
    · intro v _ hv
      change inner ℂ (k v) (k w) • _ = 0
      rw [k.inner_eq_ite, if_neg hv, zero_smul]
    · simp
  simp_rw [hdiag]
  apply b.toBasis.ext
  intro w
  change Bits ι at w
  change (∑ v : Bits ι, (InnerProductSpace.rankOne ℂ (gibbsAmplitude gap β v • ket ι v)
    (gibbsAmplitude gap β v • ket ι v)).toLinearMap) (ket ι w) = _
  rw [LinearMap.sum_apply, Finset.sum_eq_single w]
  · change inner ℂ (gibbsAmplitude gap β w • ket ι w) (ket ι w) • (gibbsAmplitude gap β w • ket ι w) = _
    have hsq : (gibbsAmplitude gap β w) * gibbsAmplitude gap β w = (gibbsWordProbability gap β w : ℂ) := by
      rw [gibbsAmplitude, ← Complex.ofReal_mul, Real.mul_self_sqrt (gibbsWordProbability_nonneg gap β w)]
    have hconj : (starRingEnd ℂ) (gibbsAmplitude gap β w) = gibbsAmplitude gap β w := Complex.conj_ofReal _
    have hk : inner ℂ (ket ι w) (ket ι w) = 1 := by
      change inner ℂ (k w) (k w) = 1
      rw [k.inner_eq_ite, if_pos rfl]
    calc
      _ = (gibbsWordProbability gap β w : ℂ) • ket ι w := by
        rw [inner_smul_left, hconj, hk, mul_one, smul_smul, hsq]
      _ = _ := by
        let en : Qubit.Bitstring ι → ℝ := fun x => syndromeEnergy gap x
        have hs := spectralGibbsDensity_apply_basis b en β w
        exact (hs.trans (congrArg (fun p : ℝ => (p : ℂ) • ket ι w) (gibbsProbability_syndromeEnergy gap β w))).symm
  · intro v _ hv
    change inner ℂ (gibbsAmplitude gap β v • k v) (k w) • (gibbsAmplitude gap β v • k v) = 0
    rw [inner_smul_left, k.inner_eq_ite, if_neg hv, mul_zero, zero_smul]
  · simp

theorem gibbsInputPurification_normSq (gap : ι → ℝ) (β : ℝ) : ‖gibbsInputPurification gap β‖ ^ 2 = 1 := by
  let v := gibbsInputPurification gap β
  have h := partialTraceRightRaw_trace_preserving Reg Reg (InnerProductSpace.rankOne ℂ v v).toLinearMap
  rw [gibbsInputPurification_discard, DensityOperator.trace_one, InnerProductSpace.trace_rankOne,
    inner_self_eq_norm_sq_to_K] at h
  exact Complex.ofReal_injective ((Complex.ofReal_pow ‖v‖ 2).trans h.symm)

end

end QLDPCEncoding
