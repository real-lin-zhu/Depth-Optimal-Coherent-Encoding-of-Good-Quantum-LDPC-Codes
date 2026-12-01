import QLDPCEncoding.NativeCheckSpaces
import QLDPCEncoding.NativeNormalization

/-!
# The normalized grid for the literal check family

The check families from the two vertex types map to disjoint coordinate
rectangles. The signed code seen by the encoder is the code from the
original tensor-basis rows.
-/

namespace QLDPCEncoding

open QEC.Coding QEC.Coding.PauliSymplectic QEC.Semantics

noncomputable section

section DisjointSupport

private theorem disjoint_of_disjoint_image_support {ι : Type}
    (P : Bits ι ≃ₗ[Bit] Bits ι) (U V : Submodule Bit (Bits ι)) (S T : Set ι)
    (hU : U.map P.toLinearMap = supportedOn S) (hV : V.map P.toLinearMap = supportedOn T)
    (hd : Disjoint S T) : Disjoint U V := by
  apply Submodule.disjoint_def.mpr
  intro x hx hy
  apply P.injective
  rw [map_zero]
  have hs : P x ∈ supportedOn S := hU ▸ ⟨x, hx, rfl⟩
  have ht : P x ∈ supportedOn T := hV ▸ ⟨x, hy, rfl⟩
  funext i
  by_cases hi : i ∈ S
  · exact ht i (fun hj => Set.disjoint_left.mp hd hi hj)
  · exact hs i hi

end DisjointSupport

variable {A B C D E F G : Type} [Group G]
  [Fintype A] [Fintype B] [Fintype C] [Fintype D] [Fintype E] [Fintype F] [Fintype G]
  [DecidableEq A] [DecidableEq B] [DecidableEq C] [DecidableEq D] [DecidableEq G]
variable {L : PairedLabels A G} {R : PairedLabels B G} {H : Matrix C A Bit} {J : Matrix D B Bit}

theorem nativeXChecks_rowCode (KB : Module.Basis F Bit (LinearMap.ker J.mulVecLin)) :
    parityCheckRowCode (nativeXChecks L R H J KB) =
      ⟨xTerm (L.leftEndpoint H false) (R.rightEndpoint J false) ⊔
        xTerm (L.leftEndpoint H true) (R.rightEndpoint J true)⟩ :=
  congrArg LinearCode.mk (nativeXChecks_rowSpace L R H J KB)

theorem nativeZChecks_rowCode (KA : Module.Basis E Bit (LinearMap.ker H.mulVecLin)) :
    parityCheckRowCode (nativeZChecks L R H J KA) =
      ⟨zTerm (L.leftEndpoint H true) (R.rightEndpoint J false) ⊔
        zTerm (L.leftEndpoint H false) (R.rightEndpoint J true)⟩ :=
  congrArg LinearCode.mk (nativeZChecks_rowSpace L R H J KA)

namespace NativeNormalization

variable (N : NativeNormalization L R H J)

local instance {ι : Type} [Finite ι] (S T : Set ι) : Fintype (FreeSites S T) :=
  Fintype.ofFinite _

theorem nativeXChecks_rowSpace_eq (KB : Module.Basis F Bit (LinearMap.ker J.mulVecLin)) :
    (parityCheckRowCode (nativeXChecks L R H J KB)).carrier =
      N.left.separated.xSpace N.right.separated := by
  rw [nativeXChecks_rowSpace, SeparatedEndpoints.xSpace,
    N.left.endpoint_eq false, N.right.endpoint_eq false, N.left.endpoint_eq true,
    N.right.endpoint_eq true, xTerm_relabel, xTerm_relabel]

theorem nativeZChecks_rowSpace_eq (KA : Module.Basis E Bit (LinearMap.ker H.mulVecLin)) :
    (parityCheckRowCode (nativeZChecks L R H J KA)).carrier =
      N.left.separated.zSpace N.right.separated := by
  rw [nativeZChecks_rowSpace, SeparatedEndpoints.zSpace,
    N.left.endpoint_eq false, N.right.endpoint_eq false, N.left.endpoint_eq true,
    N.right.endpoint_eq true, zTerm_relabel, zTerm_relabel]

theorem normalizes_nativeXCorner (i : Bool) :
    (xTerm (L.leftEndpoint H i) (R.rightEndpoint J i)).map
        (N.left.separated.normalizer N.right.separated).toLinearMap =
      supportedOn {p : Face A B G | p.1 ∈ N.left.separated.pivot i ∧
        p.2.1 ∉ N.right.separated.pivot i} := by
  have he : xTerm (N.left.separated.endpoint i) (N.right.separated.endpoint i) =
      xTerm (L.leftEndpoint H i) (R.rightEndpoint J i) := by
    rw [N.left.endpoint_eq, N.right.endpoint_eq, xTerm_relabel]
  rw [← he, SeparatedEndpoints.normalizer, transport_xTerm _ _ _ _ (N.commute.x i),
    N.left.separated.separates, N.right.separated.separates, xTerm_rectangle]

theorem normalizes_nativeZCorner (i : Bool) :
    (zTerm (L.leftEndpoint H (!i)) (R.rightEndpoint J i)).map
        (transpose (N.left.separated.normalizer N.right.separated).symm.toLinearMap) =
      supportedOn {p : Face A B G | p.1 ∉ N.left.separated.pivot (!i) ∧
        p.2.1 ∈ N.right.separated.pivot i} := by
  have he : zTerm (N.left.separated.endpoint (!i)) (N.right.separated.endpoint i) =
      zTerm (L.leftEndpoint H (!i)) (R.rightEndpoint J i) := by
    rw [N.left.endpoint_eq, N.right.endpoint_eq, zTerm_relabel]
  rw [← he, SeparatedEndpoints.normalizer,
    transport_zTerm _ _ _ _ N.commute.changes (N.commute.z i),
    N.left.separated.separates, N.right.separated.separates, zTerm_rectangle]

include N in
/-- All X syndrome assignments are attained by binary words. -/
theorem nativeXChecks_surjective (KB : Module.Basis F Bit (LinearMap.ker J.mulVecLin)) :
    Function.Surjective (nativeXChecks L R H J KB) := by
  refine nativeXChecks_surjective_of_disjoint L R H J KB N.left.endpoint_surjective ?_
  refine disjoint_of_disjoint_image_support _ _ _ _ _ (N.normalizes_nativeXCorner false)
    (N.normalizes_nativeXCorner true) ?_
  exact Set.disjoint_left.mpr fun _ hp hq => Finset.disjoint_left.mp N.left.separated.disjoint hp.1 hq.1

include N in
/-- All Z syndrome assignments are attained by binary words. -/
theorem nativeZChecks_surjective (KA : Module.Basis E Bit (LinearMap.ker H.mulVecLin)) :
    Function.Surjective (nativeZChecks L R H J KA) := by
  refine nativeZChecks_surjective_of_disjoint L R H J KA N.right.endpoint_surjective ?_
  refine disjoint_of_disjoint_image_support
    (transposeEquiv (N.left.separated.normalizer N.right.separated).symm) _ _ _ _
    (N.normalizes_nativeZCorner false) (N.normalizes_nativeZCorner true) ?_
  exact Set.disjoint_left.mpr fun _ hp hq => Finset.disjoint_left.mp N.right.separated.disjoint hp.2 hq.2

/-- The number of physical sites holding the arbitrary logical input. -/
theorem card_free :
    Nat.card (FreeSites (N.left.separated.xFixed N.right.separated)
      (N.left.separated.zFixed N.right.separated)) =
      (Fintype.card A - 2 * Fintype.card C) * (Fintype.card B - 2 * Fintype.card D) *
        Fintype.card G :=
  card_freeSites _ _ _ _ N.left.separated.disjoint N.right.separated.disjoint
    (N.left.card_pivot false) (N.left.card_pivot true)
    (N.right.card_pivot false) (N.right.card_pivot true)

/-- Exact encoding into the signed Lean-QECert code defined by the literal checks. -/
theorem encode_range_literal (KA : Module.Basis E Bit (LinearMap.ker H.mulVecLin))
    (KB : Module.Basis F Bit (LinearMap.ker J.mulVecLin)) :
    LinearMap.range (N.left.separated.encode N.right.separated).toLinearMap =
      (binaryCSSStabilizerCodeOfParityChecks (nativeZChecks L R H J KA) (nativeXChecks L R H J KB)
        (nativeChecks_orthogonal L R H J KA KB)).code.carrier := by
  rw [SeparatedEndpoints.encode_range _ _ N.commute]
  have hx : parityCheckRowCode (nativeXChecks L R H J KB) = ⟨N.left.separated.xSpace N.right.separated⟩ :=
    congrArg LinearCode.mk (N.nativeXChecks_rowSpace_eq KB)
  have hz : parityCheckRowCode (nativeZChecks L R H J KA) = ⟨N.left.separated.zSpace N.right.separated⟩ :=
    congrArg LinearCode.mk (N.nativeZChecks_rowSpace_eq KA)
  change _ = (binaryStabilizerCommonFixedQuantumCode
    (binaryCSSCheckSet (parityCheckRowCode (nativeXChecks L R H J KB))
      (parityCheckRowCode (nativeZChecks L R H J KA)))).carrier
  rw [hx, hz]
  rfl

end NativeNormalization

end

end QLDPCEncoding
