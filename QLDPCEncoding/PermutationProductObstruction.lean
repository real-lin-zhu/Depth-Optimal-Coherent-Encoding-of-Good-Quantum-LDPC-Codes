import QLDPCEncoding.NativeDiagonalObstruction
import QLDPCEncoding.TannerProductExpansion
import QLDPCEncoding.CSSCoordinateReindex
import Mathlib.LinearAlgebra.Projection

/-!
# The permutation array obstructs product expansion
-/

namespace QLDPCEncoding

open QEC.Coding QEC.Coding.QuantumTanner Tanner

noncomputable section

variable {A : Type} [Fintype A] [DecidableEq A]

/-- The array with one nonzero entry in each row and column. -/
def permutationArray (e : Equiv.Perm A) : Bits (A × A) :=
  fun p => if p.2 = e p.1 then 1 else 0

theorem permutationArray_weight (e : Equiv.Perm A) :
    HammingWeight (permutationArray e) = Fintype.card A := by
  let place : A ↪ A × A := ⟨fun a => (a, e a), fun _ _ h => congrArg Prod.fst h⟩
  have hSupport : hammingSupport (permutationArray e) = Finset.univ.map place := by
    ext ⟨a, b⟩
    constructor
    · intro h
      have hb : b = e a := by
        by_contra he
        exact (Finset.mem_filter.mp h).2 (if_neg he)
      subst b
      exact Finset.mem_map.mpr ⟨a, Finset.mem_univ _, rfl⟩
    · rintro h
      obtain ⟨j, _, he⟩ := Finset.mem_map.mp h
      have ha : j = a := congrArg Prod.fst he
      have hb : e j = b := congrArg Prod.snd he
      subst j
      subst b
      simp [hammingSupport, permutationArray]
  rw [HammingWeight, hSupport, Finset.card_map, Finset.card_univ]

theorem permutationArray_rank (e : Equiv.Perm A) :
    (Matrix.of fun a b => permutationArray e (a, b)).rank = Fintype.card A := by
  let M : Matrix A A Bit := Matrix.of fun a b => permutationArray e (a, b)
  let U := LinearEquiv.funCongrLeft Bit Bit e
  have hM : M.mulVecLin = U.toLinearMap := by
    apply LinearMap.ext
    intro x
    funext a
    change (∑ b, permutationArray e (a, b) * x b) = x (e a)
    simp [permutationArray, ite_mul]
  change Module.finrank Bit M.mulVecLin.range = _
  rw [hM]
  exact (LinearMap.finrank_range_of_inj U.injective).trans (by simp)

/-- If the permutation sends `V` into `U`, project its columns
onto `U`. The residual rows annihilate `V`. -/
theorem permutationArray_mem_dualTensor (e : Equiv.Perm A) (U V : LinearCode Bit A)
    (hV : ∀ v ∈ V.carrier, (v ∘ e) ∈ U.carrier) :
    permutationArray e ∈ (dualTensorCode U V.dual).carrier := by
  obtain ⟨Q, hQ⟩ := U.carrier.exists_isCompl
  let proj := U.carrier.projection Q hQ
  let x := permutationArray e
  let c : Bits (A × A) := fun p => proj (columnRestriction p.2 x) p.1
  have hc : c ∈ (columnCode U).carrier := by
    intro b
    exact (U.carrier.projectionOnto Q hQ (columnRestriction b x)).property
  have hr : x - c ∈ (rowCode V.dual).carrier := by
    intro a
    apply (V.mem_dual _).mpr
    intro v hv
    have hx : (∑ b : A, v b • columnRestriction b x) = v ∘ e := by
      funext i
      simp [x, permutationArray, columnRestriction, Finset.sum_apply, smul_eq_mul, mul_ite]
    have hcx : (∑ b : A, v b • columnRestriction b c) = proj (v ∘ e) := by
      rw [← hx, map_sum]
      apply Finset.sum_congr rfl
      intro b _
      change v b • proj (columnRestriction b x) = proj (v b • columnRestriction b x)
      exact (map_smul _ _ _).symm
    have hEval (w : Bits (A × A)) : wordPairing (rowRestriction a w) v =
        (∑ b : A, v b • columnRestriction b w) a := by
      rw [wordPairing_apply, dotProduct_comm]
      simp [dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, columnRestriction, rowRestriction]
    have hFix : proj (v ∘ e) = v ∘ e := Submodule.projection_apply_left hQ ⟨_, hV v hv⟩
    rw [hEval]
    simp only [map_sub, smul_sub, Finset.sum_sub_distrib, hx, hcx, hFix, sub_self, Pi.zero_apply]
  exact Submodule.mem_sup.mpr ⟨c, hc, x - c, hr, by abel⟩

/-- Every decomposition has at least one active line per nonzero
entry, since the permutation's nonzero entries share no row or column. -/
theorem permutationArray_activeLines_lower_bound (e : Equiv.Perm A) (c r : Bits (A × A))
    (h : c + r = permutationArray e) : Fintype.card A ≤ activeColumns c + activeRows r := by
  classical
  let columns := (Finset.univ : Finset A).filter fun b => columnRestriction b c ≠ 0
  let rows := (Finset.univ : Finset A).filter fun a => rowRestriction a r ≠ 0
  have hCover : (Finset.univ : Finset A) ⊆ columns.map e.symm.toEmbedding ∪ rows := by
    intro a _
    by_cases hc : columnRestriction (e a) c ≠ 0
    · exact Finset.mem_union_left _ (Finset.mem_map.mpr
        ⟨e a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc⟩, e.symm_apply_apply _⟩)
    · apply Finset.mem_union_right _
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      intro hr
      have hC : c (a, e a) = 0 := congrFun (not_ne_iff.mp hc) a
      have hR : r (a, e a) = 0 := congrFun hr (e a)
      have hAt := congrFun h (a, e a)
      change c (a, e a) + r (a, e a) = permutationArray e (a, e a) at hAt
      simp [permutationArray, hC, hR] at hAt
  have hCard := (Finset.card_le_card hCover).trans (Finset.card_union_le _ _)
  simpa only [columns, rows, activeColumns, activeRows, Finset.card_univ, Finset.card_map] using hCard

theorem expansion_parameter_le_of_permutationArray [Nonempty A] (e : Equiv.Perm A) (U V : LinearCode Bit A)
    {ρ : ℝ} (hρ : 0 ≤ ρ) (h : HasProductExpansion U V (ρ * Fintype.card A))
    (he : permutationArray e ∈ (dualTensorCode U V).carrier) :
    ρ ≤ 1 / Fintype.card A := by
  obtain ⟨c, r, _, _, hSum, hWeight⟩ := h _ he
  have hLines : (Fintype.card A : ℝ) ≤ (activeColumns c : ℝ) + activeRows r := by
    exact_mod_cast permutationArray_activeLines_lower_bound e c r hSum
  have h := (mul_le_mul_of_nonneg_left hLines (by positivity : 0 ≤ ρ * Fintype.card A)).trans hWeight
  rw [permutationArray_weight] at h
  have hPos : (0 : ℝ) < Fintype.card A := by exact_mod_cast Fintype.card_pos
  exact (le_div_iff₀ hPos).mpr (le_of_mul_le_mul_right (by simpa only [one_mul] using h) hPos)

variable {C D G : Type} [Fintype C] [Fintype D] [Group G] [Fintype G] [DecidableEq G] [Nonempty A]
  (L : PairedLabels A G) (F : Matrix C A Bit) (J : Matrix D A Bit)

local notation "U" => parityCheckRowCode F.mulVecLin
local notation "V" => parityCheckRowCode J.mulVecLin

/-- Both row-plus-column spaces contain the permutation array in the
inverse-label example. Either product expansion estimate then bounds
the normalized expansion parameter by the inverse degree. -/
theorem inverseLabel_productExpansion_bound
    (hRel : (V).carrier = (U).carrier.map (inverseLabelEquiv L).toLinearMap)
    {ρ : ℝ} (hρ : 0 ≤ ρ) :
    (HasProductExpansion U (parityCheckKernelCode J.mulVecLin) (ρ * Fintype.card A) → ρ ≤ 1 / Fintype.card A) ∧
      (HasProductExpansion (parityCheckKernelCode F.mulVecLin) V (ρ * Fintype.card A) → ρ ≤ 1 / Fintype.card A) := by
  have hInv (v : Bits A) (hv : v ∈ (V).carrier) : (v ∘ L.inverse) ∈ (U).carrier := by
    rw [hRel] at hv
    obtain ⟨x, hx, he⟩ := Submodule.mem_map.mp hv
    change inverseLabelEquiv L x = v at he
    change inverseLabelEquiv L v ∈ (U).carrier
    rw [← he, inverseLabelEquiv_twice]
    exact hx
  have hInvDual (v : Bits A) (hv : v ∈ (V).dual.carrier) : (v ∘ L.inverse) ∈ (U).dual.carrier := by
    apply ((U).mem_dual _).mpr
    intro u hu
    have hMap : inverseLabelEquiv L u ∈ (V).carrier := by
      rw [hRel]
      exact Submodule.mem_map.mpr ⟨u, hu, rfl⟩
    change wordPairing (inverseLabelEquiv L v) u = 0
    have hPair : wordPairing (inverseLabelEquiv L v) (inverseLabelEquiv L (inverseLabelEquiv L u)) =
        wordPairing v (inverseLabelEquiv L u) := coordinateWordEquiv_pairing L.inverse _ _
    rw [inverseLabelEquiv_twice] at hPair
    exact hPair.trans (((V).mem_dual _).mp hv _ hMap)
  constructor
  · intro h
    rw [← parityCheckRowCode_dual_eq_kernelCode] at h
    exact expansion_parameter_le_of_permutationArray L.inverse U ((V).dual) hρ h
      (permutationArray_mem_dualTensor L.inverse U V hInv)
  · intro h
    rw [← parityCheckRowCode_dual_eq_kernelCode] at h
    have he := permutationArray_mem_dualTensor L.inverse ((U).dual) ((V).dual) hInvDual
    rw [LinearCode.dual_dual_eq] at he
    exact expansion_parameter_le_of_permutationArray L.inverse ((U).dual) V hρ h he

end

end QLDPCEncoding
