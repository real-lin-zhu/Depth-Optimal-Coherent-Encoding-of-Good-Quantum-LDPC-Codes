import QLDPCEncoding.NativeCheckSpaces
import QLDPCEncoding.TannerGauge
import QLDPCEncoding.TensorCheckSpan

/-!
# The local tensor spaces of the original native check rows

The literal native check lists span every local tensor at their respective
colors. Hence a word commuting with a color of checks restricts there to
the sum of the row and column spaces of the two dual constituent codes.
-/

namespace QLDPCEncoding.Tanner

open QEC.Coding QEC.Coding.QuantumTanner
open scoped BigOperators

noncomputable section

variable {A B G : Type} [Group G] [DecidableEq G] [Fintype A] [Fintype B] [Fintype G]
  (L : PairedLabels A G) (R : PairedLabels B G)

theorem wordPairing_extendCorner (v : Vertex G) (w : Bits (Face A B G)) (z : Bits (A × B)) :
    wordPairing w (extendCorner L R v z) = wordPairing (restrictCorner L R v w) z := by
  let e : Equiv.Perm (Face A B G) := (L.corner_involutive R v.1 v.2.1).toPerm
  have h : wordPairing w (extendCorner L R v z) = ∑ p : Face A B G,
      w (L.corner R v.1 v.2.1 p) * (if p.2.2 = v.2.2 then z (p.1, p.2.1) else 0) := by
    simp only [wordPairing_apply, dotProduct]
    rw [← Equiv.sum_comp e]
    apply Finset.sum_congr rfl
    intro p _
    change w (L.corner R v.1 v.2.1 p) * extendCorner L R v z (L.corner R v.1 v.2.1 p) = _
    rw [extendCorner_apply, L.corner_involutive R v.1 v.2.1 p]
  rw [h, wordPairing_apply, dotProduct]
  simp_rw [Fintype.sum_prod_type, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
    if_true, restrictCorner, faceAt]

omit [Fintype A] [Fintype B] [Fintype G] in
theorem extendCorner_tensorWord (v : Vertex G) (a : Bits A) (b : Bits B) :
    extendCorner L R v (tensorWord a b) = cornerCheck L R v.1 v.2.1 v.2.2 a b := by
  funext p
  rw [extendCorner_apply]
  rfl

omit [Fintype G] in
private theorem extendCorner_mem_of_generators {C D : Type} (v : Vertex G)
    (CA : LinearCode Bit A) (CB : LinearCode Bit B) (a : C → Bits A) (b : D → Bits B)
    (ha : Submodule.span Bit (Set.range a) = CA.carrier) (hb : Submodule.span Bit (Set.range b) = CB.carrier)
    (S : Submodule Bit (Bits (Face A B G))) (hgen : ∀ i j, extendCorner L R v (tensorWord (a i) (b j)) ∈ S)
    {z : Bits (A × B)} (hz : z ∈ (tensorCode CA CB).carrier) : extendCorner L R v z ∈ S := by
  have hS : (tensorCode CA CB).carrier ≤ S.comap (extendCorner L R v) := by
    rw [tensorCode_eq_span CA CB a b ha hb]
    apply Submodule.span_le.mpr
    rintro _ ⟨⟨i, j⟩, rfl⟩
    exact hgen i j
  exact hS hz

theorem restrictCorner_mem_dualTensor {CA : LinearCode Bit A} {CB : LinearCode Bit B}
    {S : LinearCode Bit (Face A B G)} {v : Vertex G} {w : Bits (Face A B G)} (hw : w ∈ S.dual.carrier)
    (hst : ∀ z ∈ (tensorCode CA CB).carrier, extendCorner L R v z ∈ S.carrier) :
    restrictCorner L R v w ∈ (dualTensorCode CA.dual CB.dual).carrier := by
  rw [← tensorCode_dual_carrier_eq]
  refine ((tensorCode CA CB).mem_dual _).mpr fun z hz => ?_
  rw [← wordPairing_extendCorner]
  exact S.orthogonal_of_mem_dual hw (hst z hz)

private theorem restrictCorner_mem_dualTensor_of_pairings {C D : Type} (v : Vertex G) (w : Bits (Face A B G))
    (CA : LinearCode Bit A) (CB : LinearCode Bit B) (a : C → Bits A) (b : D → Bits B)
    (ha : Submodule.span Bit (Set.range a) = CA.carrier) (hb : Submodule.span Bit (Set.range b) = CB.carrier)
    (hpair : ∀ i j, wordPairing w (extendCorner L R v (tensorWord (a i) (b j))) = 0) :
    restrictCorner L R v w ∈ (dualTensorCode CA.dual CB.dual).carrier := by
  rw [← tensorCode_dual_carrier_eq]
  apply ((tensorCode CA CB).mem_dual _).mpr
  have hker : (tensorCode CA CB).carrier ≤ LinearMap.ker (wordPairing (restrictCorner L R v w)) := by
    rw [tensorCode_eq_span CA CB a b ha hb]
    apply Submodule.span_le.mpr
    rintro _ ⟨⟨i, j⟩, rfl⟩
    apply LinearMap.mem_ker.mpr
    rw [← wordPairing_extendCorner]
    exact hpair i j
  exact fun _ hz => LinearMap.mem_ker.mp (hker hz)

private theorem parityCheckKernelCode_dual {I K : Type} [Fintype I] [Fintype K]
    (T : Bits I →ₗ[Bit] Bits K) : (parityCheckKernelCode T).dual = parityCheckRowCode T := by
  rw [← parityCheckRowCode_dual_eq_kernelCode, LinearCode.dual_dual_eq]

private theorem matrix_rows_span {I K : Type} [Fintype I] [Fintype K] (M : Matrix K I Bit) :
    Submodule.span Bit (Set.range fun i => M i) = (parityCheckRowCode M.mulVecLin).carrier := by
  classical
  have hrow (k : K) : parityCheckRow M.mulVecLin k = M k := by
    change transpose M.mulVecLin (Pi.single k 1) = _
    rw [transpose_mulVecLin]
    change M.transpose.mulVec (Pi.single k 1) = _
    rw [Matrix.mulVec_single_one]
    rfl
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨k, rfl⟩
    change M k ∈ (parityCheckRowCode M.mulVecLin).carrier
    exact hrow k ▸ parityCheckRow_mem_rowCode M.mulVecLin k
  · intro w hw
    obtain ⟨q, hq⟩ := (mem_parityCheckRowCode_iff_exists_sum_rows M.mulVecLin w).mp hw
    rw [hq]
    exact Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, (hrow k).symm⟩)

private theorem kernel_basis_span {I K J : Type} [Fintype I] [Fintype K] [Fintype J]
    (T : Bits I →ₗ[Bit] Bits K) (b : Module.Basis J Bit (LinearMap.ker T)) :
    Submodule.span Bit (Set.range fun j => (b j).val) = (parityCheckKernelCode T).carrier := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨j, rfl⟩
    exact (b j).prop
  · intro w hw
    let u : LinearMap.ker T := ⟨w, hw⟩
    have he := congrArg Subtype.val (b.equivFun.symm_apply_apply u)
    simp only [Module.Basis.equivFun_symm_apply, Submodule.coe_sum, Submodule.coe_smul] at he
    change (∑ i : J, b.equivFun u i • (b i).val) = w at he
    rw [← he]
    exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)

variable {C D E F : Type} [Fintype C] [Fintype D] [Fintype E] [Fintype F]
  (H : Matrix C A Bit) (J : Matrix D B Bit)

theorem extendCorner_mem_nativeXRows (KB : Module.Basis F Bit (LinearMap.ker J.mulVecLin))
    (v : Vertex G) (hv : vertexColor v = false) {z : Bits (A × B)}
    (hz : z ∈ (tensorCode (parityCheckRowCode H.mulVecLin) (parityCheckKernelCode J.mulVecLin)).carrier) :
    extendCorner L R v z ∈ (parityCheckRowCode (nativeXChecks L R H J KB)).carrier := by
  rcases v with ⟨i, j, g⟩
  have hij : i = j := by cases i <;> cases j <;> simp_all [vertexColor]
  subst i
  refine extendCorner_mem_of_generators L R (j, j, g) _ _ H (fun f => (KB f).val)
    (matrix_rows_span H) (kernel_basis_span J.mulVecLin KB) _ ?_ hz
  intro c f
  rw [extendCorner_tensorWord, ← nativeXChecks_row L R H J KB j c f g]
  exact parityCheckRow_mem_rowCode _ _

theorem extendCorner_mem_nativeZRows (KA : Module.Basis E Bit (LinearMap.ker H.mulVecLin))
    (v : Vertex G) (hv : vertexColor v = true) {z : Bits (A × B)}
    (hz : z ∈ (tensorCode (parityCheckKernelCode H.mulVecLin) (parityCheckRowCode J.mulVecLin)).carrier) :
    extendCorner L R v z ∈ (parityCheckRowCode (nativeZChecks L R H J KA)).carrier := by
  rcases v with ⟨i, j, g⟩
  have hij : i = !j := by cases i <;> cases j <;> simp_all [vertexColor]
  subst i
  refine extendCorner_mem_of_generators L R (!j, j, g) _ _ (fun e => (KA e).val) J
    (kernel_basis_span H.mulVecLin KA) (matrix_rows_span J) _ ?_ hz
  intro e d
  rw [extendCorner_tensorWord, ← nativeZChecks_row L R H J KA j e d g]
  exact parityCheckRow_mem_rowCode _ _

/-- Zero native X syndrome at one matched corner is the local row and
column sum test in the Z error sector. -/
theorem restrictCorner_of_nativeX_zero (KB : Module.Basis F Bit (LinearMap.ker J.mulVecLin))
    (v : Vertex G) (hv : vertexColor v = false) (w : Bits (Face A B G))
    (hz : ∀ c f, nativeXChecks L R H J KB w (v.2.1, c, f, v.2.2) = 0) :
    restrictCorner L R v w ∈ (dualTensorCode (parityCheckKernelCode H.mulVecLin) (parityCheckRowCode J.mulVecLin)).carrier := by
  rcases v with ⟨i, j, g⟩
  have hij : i = j := by cases i <;> cases j <;> simp_all [vertexColor]
  subst i
  rw [← parityCheckRowCode_dual_eq_kernelCode H.mulVecLin, ← parityCheckKernelCode_dual J.mulVecLin]
  refine restrictCorner_mem_dualTensor_of_pairings L R (j, j, g) w _ _ H (fun f => (KB f).val)
    (matrix_rows_span H) (kernel_basis_span J.mulVecLin KB) ?_
  intro c f
  rw [extendCorner_tensorWord, ← nativeXChecks_row L R H J KB j c f g,
    wordPairing_apply, dotProduct_comm, ← wordPairing_apply, pairing_parityCheckRow]
  exact hz c f

/-- Zero native Z syndrome at one unmatched corner is the local row and
column sum test in the X error sector. -/
theorem restrictCorner_of_nativeZ_zero (KA : Module.Basis E Bit (LinearMap.ker H.mulVecLin))
    (v : Vertex G) (hv : vertexColor v = true) (w : Bits (Face A B G))
    (hz : ∀ e d, nativeZChecks L R H J KA w (v.2.1, e, d, v.2.2) = 0) :
    restrictCorner L R v w ∈ (dualTensorCode (parityCheckRowCode H.mulVecLin) (parityCheckKernelCode J.mulVecLin)).carrier := by
  rcases v with ⟨i, j, g⟩
  have hij : i = !j := by cases i <;> cases j <;> simp_all [vertexColor]
  subst i
  rw [← parityCheckKernelCode_dual H.mulVecLin, ← parityCheckRowCode_dual_eq_kernelCode J.mulVecLin]
  refine restrictCorner_mem_dualTensor_of_pairings L R (!j, j, g) w _ _ (fun e => (KA e).val) J
    (kernel_basis_span H.mulVecLin KA) (matrix_rows_span J) ?_
  intro e d
  rw [extendCorner_tensorWord, ← nativeZChecks_row L R H J KA j e d g,
    wordPairing_apply, dotProduct_comm, ← wordPairing_apply, pairing_parityCheckRow]
  exact hz e d

end

end QLDPCEncoding.Tanner
