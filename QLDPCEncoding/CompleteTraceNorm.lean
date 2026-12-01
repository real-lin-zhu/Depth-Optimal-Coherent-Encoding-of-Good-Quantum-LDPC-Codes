import QEC.Semantics.Channels.ChoiKraus
import QLDPCEncoding.ReferenceOperators

/-!
# Trace norm contraction with a finite reference

The adjoint of a complete Kraus sum is compression of a test operator
by the isometry that stacks the Kraus outputs. Trace duality then gives
contraction on arbitrary input operators.
-/

namespace QLDPCEncoding

open QEC.Semantics

noncomputable section

variable {ι H : Type} [Fintype ι] [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteQuantumSystem H]

private def krausStack (E : FiniteKrausFamily ι H H) : H →ₗ[ℂ] ReferenceRegister ι H where
  toFun x := WithLp.toLp 2 (fun i => E.operator i x)
  map_add' x y := PiLp.ext fun i => (E.operator i).map_add x y
  map_smul' c x := PiLp.ext fun i => (E.operator i).map_smul c x

private theorem krausStack_adjoint (E : FiniteKrausFamily ι H H) (v : ReferenceRegister ι H) :
    (krausStack E).adjoint v = ∑ i, (E.operator i).adjoint (v i) := by
  apply ext_inner_right ℂ
  intro x
  rw [LinearMap.adjoint_inner_left, PiLp.inner_apply, sum_inner]
  simp only [LinearMap.adjoint_inner_left]
  rfl

private theorem krausStack_norm_preserving (E : FiniteKrausFamily ι H H) (hE : E.Complete) (x : H) :
    ‖krausStack E x‖ = ‖x‖ := by
  apply (LinearMap.norm_map_iff_inner_map_map (krausStack E)).mpr _ x
  intro u v
  have hu : (krausStack E).adjoint (krausStack E u) = u := by
    rw [krausStack_adjoint]
    change (∑ i, (E.operator i).adjoint (E.operator i u)) = u
    simpa only [LinearMap.sum_apply, LinearMap.comp_apply, Module.End.one_apply] using DFunLike.congr_fun hE u
  rw [← LinearMap.adjoint_inner_left, hu]

private theorem operatorNorm_krausCompression_le (E : FiniteKrausFamily ι H H) (hE : E.Complete)
    (B : Operator H) :
    operatorNorm (∑ i, (E.operator i).adjoint * (B * E.operator i)) ≤ operatorNorm B := by
  let V := krausStack E
  have hv : ‖V.toContinuousLinearMap‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro x
    change ‖krausStack E x‖ ≤ 1 * ‖x‖
    rw [krausStack_norm_preserving E hE, one_mul]
  have hadj : ‖V.adjoint.toContinuousLinearMap‖ ≤ 1 := by
    let : CompleteSpace H := FiniteDimensional.complete ℂ H
    let : CompleteSpace (ReferenceRegister ι H) := FiniteDimensional.complete ℂ _
    rw [LinearMap.adjoint_toContinuousLinearMap, LinearIsometryEquiv.norm_map]
    exact hv
  have he : ∑ i, (E.operator i).adjoint * (B * E.operator i) =
      V.adjoint.comp ((onReference B).comp V) := by
    apply LinearMap.ext
    intro x
    rw [LinearMap.sum_apply]
    change (∑ i, (E.operator i).adjoint (B (E.operator i x))) = V.adjoint (onReference B (V x))
    rw [krausStack_adjoint E]
    rfl
  rw [he]
  let A := V.adjoint.toContinuousLinearMap
  let T := (onReference (ι := ι) B).toContinuousLinearMap
  let C := V.toContinuousLinearMap
  change ‖A.comp (T.comp C)‖ ≤ operatorNorm B
  have hT : ‖T‖ ≤ operatorNorm B := onReference_norm_le B
  calc
    _ ≤ ‖A‖ * ‖T.comp C‖ := A.opNorm_comp_le _
    _ ≤ ‖A‖ * (‖T‖ * ‖C‖) := mul_le_mul_of_nonneg_left (T.opNorm_comp_le C) (norm_nonneg _)
    _ ≤ 1 * (operatorNorm B * 1) :=
      mul_le_mul hadj (mul_le_mul hT hv C.opNorm_nonneg (operatorNorm_nonneg _))
        (mul_nonneg T.opNorm_nonneg C.opNorm_nonneg) zero_le_one
    _ = _ := by rw [mul_one, one_mul]

/-- A finite complete Kraus sum contracts the trace norm on all operators. -/
theorem traceNorm_inducedMap_le (E : FiniteKrausFamily ι H H) (hE : E.Complete) (A : Operator H) :
    traceNorm (E.inducedMap A) ≤ traceNorm A := by
  apply (tracePairing (E.inducedMap A)).opNorm_le_bound (traceNorm_nonneg A)
  intro B
  let D : Operator H := ∑ i, (E.operator i).adjoint * (B.toLinearMap * E.operator i)
  have htrace : tracePairing (E.inducedMap A) B = tracePairing A (LinearMap.toContinuousLinearMap D) := by
    change LinearMap.trace ℂ H (B.toLinearMap * E.inducedMap A) = LinearMap.trace ℂ H (D * A)
    simp only [D, FiniteKrausFamily.inducedMap_apply, ← Module.End.mul_eq_comp, Finset.mul_sum,
      Finset.sum_mul, map_sum]
    apply Finset.sum_congr rfl
    intro i _
    let e := E.operator i
    calc
      _ = LinearMap.trace ℂ H (((B.toLinearMap * e) * A) * e.adjoint) := by simp only [e, mul_assoc]
      _ = LinearMap.trace ℂ H (e.adjoint * ((B.toLinearMap * e) * A)) := LinearMap.trace_mul_comm ℂ _ _
      _ = _ := by simp only [e, mul_assoc]
  rw [htrace]
  exact ((tracePairing A).le_opNorm _).trans
    (mul_le_mul_of_nonneg_left (operatorNorm_krausCompression_le E hE B.toLinearMap) (traceNorm_nonneg A))

private theorem kraus_onReference_complete (E : FiniteKrausFamily ι H H) (hE : E.Complete) (m : ℕ) :
    (⟨fun i => onReference (E.operator i)⟩ : FiniteKrausFamily ι (ReferenceRegister (Fin m) H)
      (ReferenceRegister (Fin m) H)).Complete := by
  apply LinearMap.ext
  intro x
  apply PiLp.ext
  intro j
  let p : ReferenceRegister (Fin m) H →ₗ[ℂ] H := PiLp.projₗ 2 _ j
  change p ((∑ i, (onReference (E.operator i)).adjoint.comp (onReference (E.operator i))) x) = x j
  rw [LinearMap.sum_apply, map_sum p]
  simp only [onReference_adjoint, LinearMap.comp_apply]
  change (∑ i, (E.operator i).adjoint (E.operator i (x j))) = x j
  simpa only [LinearMap.sum_apply, LinearMap.comp_apply, Module.End.one_apply] using DFunLike.congr_fun hE (x j)

/-- A channel tensored with an identity of any finite dimension contracts
the trace norm. Both sides use Lean-QECert's operator trace norm. -/
theorem traceNorm_channel_onReference_le (Φ : QuantumChannel H H) (m : ℕ) (M : OperatorMatrix m H) :
    traceNorm (operatorOfBlocks m (OperatorMatrix.map Φ.toLinearMap M)) ≤ traceNorm (operatorOfBlocks m M) := by
  obtain ⟨p, E, hE, hΦ⟩ := Φ.exists_finiteKrausFamily_representation
  let T : FiniteKrausFamily (Fin p) (ReferenceRegister (Fin m) H) (ReferenceRegister (Fin m) H) :=
    ⟨fun i => onReference (E.operator i)⟩
  let branch (i : Fin p) : OperatorMatrix m H :=
    fun j k => (E.operator i).comp ((M j k).comp (E.operator i).adjoint)
  have hMap : OperatorMatrix.map Φ.toLinearMap M =
      ∑ i, branch i := by
    apply Matrix.ext
    intro j k
    change Φ.toLinearMap (M j k) = (∑ i, branch i) j k
    rw [← hΦ, FiniteKrausFamily.inducedMap_apply, Matrix.sum_apply]
  rw [hMap, map_sum]
  have he : (∑ i, operatorOfBlocks m (branch i)) =
      T.inducedMap (operatorOfBlocks m M) := by
    rw [FiniteKrausFamily.inducedMap_apply]
    apply Finset.sum_congr rfl
    intro i _
    exact operatorOfBlocks_map_conjugation (E.operator i) M
  rw [he]
  exact traceNorm_inducedMap_le T (kraus_onReference_complete E hE m) _

end

end QLDPCEncoding
