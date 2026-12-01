import QLDPCEncoding.SystematicEncoder

/-!
# Endpoint and local dual lifts of the native syndromes

The endpoint factor solves on its own pivot bank. The other line uses
the transpose dual of the given kernel basis, at each local address.
The two corner contributions are added in the original face coordinates.
-/

namespace QLDPCEncoding

open QEC.Coding

noncomputable section

section DualBasis

variable {A C E G : Type} [Fintype A] [Fintype E] [Fintype G]

/-- A right section of the transpose of the chosen kernel-basis matrix. -/
def kernelDualMap (H : Bits A →ₗ[Bit] Bits C) (K : Module.Basis E Bit (LinearMap.ker H)) :
    Bits E →ₗ[Bit] Bits A :=
  transpose ((kernelBasisMap H K).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr (kernelBasisMap_injective H K))).choose

theorem transpose_kernelBasisMap_comp_dual (H : Bits A →ₗ[Bit] Bits C)
    (K : Module.Basis E Bit (LinearMap.ker H)) :
    (transpose (kernelBasisMap H K)).comp (kernelDualMap H K) = LinearMap.id := by
  rw [kernelDualMap, ← transpose_comp,
    ((kernelBasisMap H K).exists_leftInverse_of_injective
      (LinearMap.ker_eq_bot.mpr (kernelBasisMap_injective H K))).choose_spec, transpose_id]

/-- Apply the local dual in the endpoint view and return to physical coordinates. -/
def kernelDualLineLift (H : Bits A →ₗ[Bit] Bits C) (K : Module.Basis E Bit (LinearMap.ker H))
    (view : Equiv.Perm (A × G)) : Line E G →ₗ[Bit] Line A G :=
  (LinearEquiv.funCongrLeft Bit Bit view).symm.toLinearMap.comp (atAddresses (kernelDualMap H K))

theorem transpose_kernelLineLift_comp_dual (H : Bits A →ₗ[Bit] Bits C)
    (K : Module.Basis E Bit (LinearMap.ker H)) (view : Equiv.Perm (A × G)) :
    (transpose (kernelLineLift H K view)).comp (kernelDualLineLift H K view) = LinearMap.id := by
  rw [kernelLineLift, transpose_comp, transpose_atAddresses, LinearEquiv.funCongrLeft_symm,
    transpose_funCongrLeft, Equiv.symm_symm]
  apply LinearMap.ext
  intro y
  change atAddresses (transpose (kernelBasisMap H K))
    ((LinearEquiv.funCongrLeft Bit Bit view) ((LinearEquiv.funCongrLeft Bit Bit view).symm
      (atAddresses (kernelDualMap H K) y))) = y
  rw [LinearEquiv.apply_symm_apply, ← LinearMap.comp_apply, ← atAddresses_comp,
    transpose_kernelBasisMap_comp_dual]
  rfl

end DualBasis

section EndpointBanks

variable {A C G : Type} [Group G] [Fintype A] [Fintype C] [Fintype G]
  [DecidableEq A] [DecidableEq C]
variable {L : PairedLabels A G} {H : Matrix C A Bit}

private theorem selectLine_padLine_disjoint (s t : Finset A) (hd : Disjoint s t) (x : Line t G) :
    selectLine s (padLine t x) = 0 := by
  funext ⟨a, g⟩
  simp [Finset.disjoint_left.mp hd a.property]

private theorem liftAtPivot_spec (T : Bool → Line A G →ₗ[Bit] Line C G)
    (changeOfBasis : Line A G ≃ₗ[Bit] Line A G) (s : Bool → Finset A)
    (pivot : (i : Bool) → Line (s i) G ≃ₗ[Bit] Line C G)
    (hd : Disjoint (s false) (s true))
    (hT : ∀ j, (T j).comp changeOfBasis.toLinearMap = (pivot j).toLinearMap.comp (selectLine (s j)))
    (i j : Bool) :
    (T j).comp (changeOfBasis.toLinearMap.comp ((padLine (s i)).comp (pivot i).symm.toLinearMap)) =
      if j = i then LinearMap.id else 0 := by
  apply LinearMap.ext
  intro y
  let x := padLine (s i) ((pivot i).symm y)
  have he := DFunLike.congr_fun (hT j) x
  change T j (changeOfBasis x) = pivot j (selectLine (s j) x) at he
  change T j (changeOfBasis x) = (if j = i then LinearMap.id else 0 : Module.End Bit (Line C G)) y
  rw [he]
  by_cases hji : j = i
  · subst j
    simp [x]
  · have hs : Disjoint (s j) (s i) := by
      cases i <;> cases j <;> simp_all [disjoint_comm]
    simp [x, hji, selectLine_padLine_disjoint _ _ hs]

namespace SystematicNativePivot

variable (P : SystematicNativePivot L H)

/-- Solve the selected left endpoint and place it in its own pivot bank. -/
def leftSyndromeLift (i : Bool) : Line C G →ₗ[Bit] Line A G :=
  P.leftChange.toLinearMap.comp ((padLine (P.pivotLabels i)).comp (P.leftPivotChange i).symm.toLinearMap)

theorem leftEndpoint_comp_syndromeLift (i j : Bool) :
    (L.leftEndpoint H j).comp (P.leftSyndromeLift i) = if j = i then LinearMap.id else 0 :=
  liftAtPivot_spec _ _ _ _ P.pivotLabels_disjoint P.leftEndpoint_after_change i j

end SystematicNativePivot

variable (Q : SystematicNativePivot L.reverseTranslations H)

/-- Solve the selected right endpoint and place it in its own pivot bank. -/
def SystematicNativePivot.rightSyndromeLift (i : Bool) : Line C G →ₗ[Bit] Line A G :=
  Q.rightChange.toLinearMap.comp ((padLine (Q.pivotLabels i)).comp (Q.rightPivotChange i).symm.toLinearMap)

theorem SystematicNativePivot.rightEndpoint_comp_syndromeLift (i j : Bool) :
    (L.rightEndpoint H j).comp (Q.rightSyndromeLift i) = if j = i then LinearMap.id else 0 := by
  classical
  apply liftAtPivot_spec _ _ _ _ Q.pivotLabels_disjoint
  intro h
  rw [rightEndpoint_eq_regularBlock]
  exact Q.rightRegularEndpoint_after_change h

end EndpointBanks

section NativeSections

variable {A B C D E F G : Type} [Group G]
  [Fintype A] [Fintype B] [Fintype C] [Fintype D] [Fintype E] [Fintype F] [Fintype G]
  [DecidableEq A] [DecidableEq B] [DecidableEq C] [DecidableEq D] [DecidableEq G]
variable {L : PairedLabels A G} {R : PairedLabels B G} {H : Matrix C A Bit} {J : Matrix D B Bit}
variable (P : SystematicNativePivot L H) (Q : SystematicNativePivot R.reverseTranslations J)
variable (KA : Module.Basis E Bit (LinearMap.ker H.mulVecLin))
  (KB : Module.Basis F Bit (LinearMap.ker J.mulVecLin))

def nativeXCornerLift (i : Bool) : Bits (Face C F G) →ₗ[Bit] Bits (Face A B G) :=
  (leftLine (P.leftSyndromeLift i)).comp (rightLine (kernelDualLineLift J.mulVecLin KB (R.rightOrientation i)))

def nativeZCornerLift (i : Bool) : Bits (Face E D G) →ₗ[Bit] Bits (Face A B G) :=
  (rightLine (Q.rightSyndromeLift i)).comp (leftLine (kernelDualLineLift H.mulVecLin KA (L.leftOrientation (!i))))

theorem xCornerSyndrome_lift (i j : Bool) (u : Bits (Face C F G)) :
    transpose (xCornerSynthesis L R H J KB j j) (nativeXCornerLift (R := R) P KB i u) =
      if j = i then u else 0 := by
  simp only [xCornerSynthesis, transpose_comp, transpose_rightLine, transpose_leftLine,
    transpose_transpose, nativeXCornerLift, LinearMap.comp_apply]
  rw [← LinearMap.comp_apply (leftLine (L.leftEndpoint H j)) (leftLine (P.leftSyndromeLift i)),
    ← leftLine_comp, P.leftEndpoint_comp_syndromeLift]
  by_cases h : j = i
  · subst j
    simp only [eq_self, if_true, leftLine_id, LinearMap.comp_apply, LinearMap.id_apply]
    rw [← LinearMap.comp_apply, ← rightLine_comp, transpose_kernelLineLift_comp_dual, rightLine_id]
    rfl
  · rw [if_neg h, if_neg h]
    change rightLine _ 0 = 0
    exact map_zero _

theorem zCornerSyndrome_lift (i j : Bool) (v : Bits (Face E D G)) :
    transpose (zCornerSynthesis L R H J KA (!j) j) (nativeZCornerLift (L := L) Q KA i v) =
      if j = i then v else 0 := by
  simp only [zCornerSynthesis, transpose_comp, transpose_rightLine, transpose_leftLine,
    transpose_transpose, nativeZCornerLift, LinearMap.comp_apply]
  rw [← LinearMap.comp_apply (rightLine (R.rightEndpoint J j)) (rightLine (Q.rightSyndromeLift i)),
    ← rightLine_comp, Q.rightEndpoint_comp_syndromeLift]
  by_cases h : j = i
  · subst j
    simp only [eq_self, if_true, rightLine_id, LinearMap.comp_apply, LinearMap.id_apply]
    rw [← LinearMap.comp_apply, ← leftLine_comp, transpose_kernelLineLift_comp_dual, leftLine_id]
    rfl
  · rw [if_neg h, if_neg h]
    change leftLine _ 0 = 0
    exact map_zero _

private theorem nativeXChecks_at_corner (x : Bits (Face A B G)) (j : Bool) (c : C) (f : F) (g : G) :
    nativeXChecks L R H J KB x (j, c, f, g) = transpose (xCornerSynthesis L R H J KB j j) x (c, f, g) := by
  rw [← pairing_parityCheckRow (nativeXChecks L R H J KB), nativeXChecks_row,
    transpose_xCornerSynthesis_apply]

private theorem nativeZChecks_at_corner (x : Bits (Face A B G)) (j : Bool) (e : E) (d : D) (g : G) :
    nativeZChecks L R H J KA x (j, e, d, g) = transpose (zCornerSynthesis L R H J KA (!j) j) x (e, d, g) := by
  rw [← pairing_parityCheckRow (nativeZChecks L R H J KA), nativeZChecks_row,
    transpose_zCornerSynthesis_apply]

/-- The binary Z support for a prescribed literal X syndrome. -/
def nativeXSyndromeLift : Bits (Bool × Face C F G) →ₗ[Bit] Bits (Face A B G) :=
  (nativeXCornerLift (R := R) P KB false).comp (LinearMap.funLeft Bit Bit (Prod.mk false)) +
    (nativeXCornerLift (R := R) P KB true).comp (LinearMap.funLeft Bit Bit (Prod.mk true))

/-- The binary X support for a prescribed literal Z syndrome. -/
def nativeZSyndromeLift : Bits (Bool × Face E D G) →ₗ[Bit] Bits (Face A B G) :=
  (nativeZCornerLift (L := L) Q KA false).comp (LinearMap.funLeft Bit Bit (Prod.mk false)) +
    (nativeZCornerLift (L := L) Q KA true).comp (LinearMap.funLeft Bit Bit (Prod.mk true))

theorem nativeXChecks_comp_syndromeLift :
    (nativeXChecks L R H J KB).comp (nativeXSyndromeLift (R := R) P KB) = LinearMap.id := by
  apply LinearMap.ext
  intro y
  funext ⟨j, c, f, g⟩
  simp only [nativeXSyndromeLift, LinearMap.comp_apply, LinearMap.add_apply,
    map_add, Pi.add_apply, LinearMap.id_apply, nativeXChecks_at_corner,
    xCornerSyndrome_lift]
  cases j <;> simp [LinearMap.funLeft]

theorem nativeZChecks_comp_syndromeLift :
    (nativeZChecks L R H J KA).comp (nativeZSyndromeLift (L := L) Q KA) = LinearMap.id := by
  apply LinearMap.ext
  intro y
  funext ⟨j, e, d, g⟩
  simp only [nativeZSyndromeLift, LinearMap.comp_apply, LinearMap.add_apply,
    map_add, Pi.add_apply, LinearMap.id_apply, nativeZChecks_at_corner,
    zCornerSyndrome_lift]
  cases j <;> simp [LinearMap.funLeft]

end NativeSections

end

end QLDPCEncoding
