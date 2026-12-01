import QLDPCEncoding.LogicalSlices
import QLDPCEncoding.NativeThermal

/-!
# Physical bases of the two logical sectors

The unit completions give independent representatives modulo the literal
stabilizers. The check counts show that every logical class has a unique
representative in their span.
-/

namespace QLDPCEncoding

open QEC.Coding QEC.Coding.CSSGibbs QEC.Coding.PauliSymplectic

noncomputable section

section Synthesis

variable {ι I : Type} [Fintype ι] [Fintype I]

/-- Form a linear combination of the completed rows or columns. -/
def synthesizeSlices (v : I → Bits ι) : Bits I →ₗ[Bit] Bits ι :=
  ∑ i, (LinearMap.proj i).smulRight (v i)

theorem synthesizeSlices_apply (v : I → Bits ι) (x : Bits I) :
    synthesizeSlices v x = ∑ i, x i • v i := by
  simp only [synthesizeSlices, LinearMap.sum_apply, LinearMap.smulRight_apply, LinearMap.proj_apply]

private theorem synthesis_pairing [DecidableEq I] (v w : I → Bits ι)
    (h : ∀ i j, wordPairing (v i) (w j) = if i = j then 1 else 0) (x : Bits I) (j : I) :
    wordPairing (synthesizeSlices v x) (w j) = x j := by
  rw [synthesizeSlices_apply, map_sum, LinearMap.sum_apply]
  simp_rw [map_smul, LinearMap.smul_apply, smul_eq_mul, h, mul_ite, mul_one, mul_zero]
  simp

private theorem slice_complement [DecidableEq I] {κP κQ : Type} [Fintype κP] [Fintype κQ]
    (P : Bits ι →ₗ[Bit] Bits κP) (Q : Bits ι →ₗ[Bit] Bits κQ) (v w : I → Bits ι)
    (hP : Function.Surjective P) (hQ : Function.Surjective Q)
    (hv : ∀ i, v i ∈ (parityCheckKernelCode P).carrier)
    (hw : ∀ i, w i ∈ (parityCheckRowCode Q).dual.carrier)
    (htriv : (parityCheckRowCode Q).carrier ≤ (parityCheckKernelCode P).carrier)
    (hpair : ∀ i j, wordPairing (v i) (w j) = if i = j then 1 else 0)
    (hcard : Fintype.card κP + Fintype.card κQ + Fintype.card I = Fintype.card ι) :
    Function.Injective (synthesizeSlices v) ∧
      Disjoint (LinearMap.range (synthesizeSlices v)) (parityCheckRowCode Q).carrier ∧
      LinearMap.range (synthesizeSlices v) ⊔ (parityCheckRowCode Q).carrier =
        (parityCheckKernelCode P).carrier := by
  classical
  have hinj : Function.Injective (synthesizeSlices v) := by
    intro x y hxy
    funext j
    have he := congrArg (fun z => wordPairing z (w j)) hxy
    simpa only [synthesis_pairing v w hpair] using he
  have hd : Disjoint (LinearMap.range (synthesizeSlices v)) (parityCheckRowCode Q).carrier := by
    apply Submodule.disjoint_def.mpr
    rintro _ ⟨x, rfl⟩ hx
    have hz : x = 0 := by
      funext j
      calc
        x j = wordPairing (synthesizeSlices v x) (w j) := (synthesis_pairing v w hpair x j).symm
        _ = 0 := (parityCheckRowCode Q).dual_orthogonal hx (hw j)
    rw [hz, map_zero]
  refine ⟨hinj, hd, Submodule.eq_of_le_of_finrank_le (sup_le ?_ htriv) ?_⟩
  · rintro _ ⟨x, rfl⟩
    rw [synthesizeSlices_apply]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (hv i)
  · have hs := (LinearEquiv.ofInjective (synthesizeSlices v) hinj).finrank_eq
    rw [Module.finrank_fintype_fun_eq_card] at hs
    have hq := checkRank_eq_rowDimension Q
    rw [checkRank_of_surjective Q hQ, Dimension_eq_finrank_carrier] at hq
    have hp := LinearMap.finrank_range_add_finrank_ker P
    rw [LinearMap.range_eq_top.mpr hP, finrank_top, Module.finrank_fintype_fun_eq_card,
      Module.finrank_fintype_fun_eq_card] at hp
    have hsum := Submodule.finrank_sup_add_finrank_inf_eq
      (LinearMap.range (synthesizeSlices v)) (parityCheckRowCode Q).carrier
    rw [hd.eq_bot, finrank_bot, add_zero, ← hs, ← hq] at hsum
    change Module.finrank Bit (LinearMap.ker P) ≤ _
    omega

end Synthesis

variable {A B C D E F G : Type} [Group G]
  [Fintype A] [Fintype B] [Fintype C] [Fintype D] [Fintype E] [Fintype F] [Fintype G]
  [DecidableEq A] [DecidableEq B] [DecidableEq C] [DecidableEq D] [DecidableEq G]
variable {L : PairedLabels A G} {R : PairedLabels B G} {H : Matrix C A Bit} {J : Matrix D B Bit}

namespace NativeNormalization

variable (N : NativeNormalization L R H J)
variable (KA : Module.Basis E Bit (LinearMap.ker H.mulVecLin))
  (KB : Module.Basis F Bit (LinearMap.ker J.mulVecLin))

include KA KB in
private theorem card_slice_labels :
    Fintype.card (Bool × Face E D G) + Fintype.card (Bool × Face C F G) +
      Fintype.card (N.left.separated.freeLabels × N.right.separated.freeLabels × G) =
      Fintype.card (Face A B G) := by
  have h := (Nat.card_congr (freeSiteEquiv (G := G) _ _ _ _ N.left.separated.disjoint
    N.right.separated.disjoint)).trans Nat.card_eq_fintype_card
  change Nat.card (FreeSites (N.left.separated.xFixed N.right.separated)
    (N.left.separated.zFixed N.right.separated)) =
    Fintype.card (N.left.separated.freeLabels × N.right.separated.freeLabels × G) at h
  rw [← h]
  exact N.nativeChecks_card_add_free KA KB

private theorem completedRow_mem_kernel (p : N.left.separated.freeLabels × N.right.separated.freeLabels × G) :
    completedRow N.left N.right p ∈ (parityCheckKernelCode (nativeZChecks L R H J KA)).carrier := by
  rw [← parityCheckRowCode_dual_eq_kernelCode, nativeZChecks_rowCode]
  exact placeRow_mem_zDual (L.leftEndpoint H) (R.rightEndpoint J) _ _

private theorem completedColumn_mem_kernel (p : N.left.separated.freeLabels × N.right.separated.freeLabels × G) :
    completedColumn N.left N.right p ∈ (parityCheckKernelCode (nativeXChecks L R H J KB)).carrier := by
  rw [← parityCheckRowCode_dual_eq_kernelCode, nativeXChecks_rowCode]
  exact placeColumn_mem_xDual (L.leftEndpoint H) (R.rightEndpoint J) _ _

/-- The completed physical rows give a basis of the pure X logical quotient. -/
theorem row_slice_basis :
    let S := synthesizeSlices (completedRow N.left N.right)
    let P := nativeZChecks L R H J KA
    let Q := nativeXChecks L R H J KB
    Function.Injective S ∧ Disjoint (LinearMap.range S) (parityCheckRowCode Q).carrier ∧
      LinearMap.range S ⊔ (parityCheckRowCode Q).carrier = (parityCheckKernelCode P).carrier := by
  dsimp only
  refine slice_complement _ _ _ (completedColumn N.left N.right)
    (N.nativeZChecks_surjective KA) (N.nativeXChecks_surjective KB)
    (N.completedRow_mem_kernel KA) ?_ ?_ (wordPairing_completedRow_completedColumn N.left N.right)
    (N.card_slice_labels KA KB)
  · rw [parityCheckRowCode_dual_eq_kernelCode]
    exact N.completedColumn_mem_kernel KB
  · rw [← parityCheckRowCode_dual_eq_kernelCode]
    apply (parityCheckRows_orthogonal_iff_rowCode_le_dual _ _).mp
    intro q p
    rw [wordPairing_apply, dotProduct_comm, ← wordPairing_apply]
    exact nativeChecks_orthogonal L R H J KA KB p q

/-- The completed physical columns give a basis of the pure Z logical quotient. -/
theorem column_slice_basis :
    let S := synthesizeSlices (completedColumn N.left N.right)
    let P := nativeZChecks L R H J KA
    let Q := nativeXChecks L R H J KB
    Function.Injective S ∧ Disjoint (LinearMap.range S) (parityCheckRowCode P).carrier ∧
      LinearMap.range S ⊔ (parityCheckRowCode P).carrier = (parityCheckKernelCode Q).carrier := by
  dsimp only
  refine slice_complement _ _ _ (completedRow N.left N.right)
    (N.nativeXChecks_surjective KB) (N.nativeZChecks_surjective KA)
    (N.completedColumn_mem_kernel KB) ?_ ?_ ?_ ?_
  · rw [parityCheckRowCode_dual_eq_kernelCode]
    exact N.completedRow_mem_kernel KA
  · rw [← parityCheckRowCode_dual_eq_kernelCode]
    exact (parityCheckRows_orthogonal_iff_rowCode_le_dual _ _).mp (nativeChecks_orthogonal L R H J KA KB)
  · intro p q
    rw [wordPairing_apply, dotProduct_comm, ← wordPairing_apply,
      wordPairing_completedRow_completedColumn]
    by_cases h : p = q <;> simp [h, eq_comm]
  · rw [add_comm (Fintype.card (Bool × Face C F G)) (Fintype.card (Bool × Face E D G))]
    exact N.card_slice_labels KA KB

end NativeNormalization

end

end QLDPCEncoding
