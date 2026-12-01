import QLDPCEncoding.LogicalSlices
import QLDPCEncoding.NativeCompatibility
import QEC.Coding.CSS.Distance

/-!
# Physical slices give upper bounds on the sector distances

Each nonzero line word placed on a free slice survives the stabilizers.
Its weight is unchanged, so a minimum line word bounds the corresponding
Lean-QECert CSS sector distance.
-/

namespace QLDPCEncoding

open QEC.Coding QEC.Coding.PauliSymplectic

noncomputable section

private theorem weight_of_extension {ι κ : Type} [Fintype ι] [Fintype κ]
    (e : ι ↪ κ) (w : Bits ι) (v : Bits κ) (hon : ∀ i, v (e i) = w i)
    (hoff : ∀ j ∉ Set.range e, v j = 0) : HammingWeight v = HammingWeight w := by
  classical
  have hs : hammingSupport v = (hammingSupport w).map e := by
    ext j
    simp only [hammingSupport, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro hj
      have hm : j ∈ Set.range e := by
        by_contra he
        exact hj (hoff j he)
      obtain ⟨i, rfl⟩ := hm
      exact ⟨i, fun h => hj ((hon i).trans h), rfl⟩
    · rintro ⟨i, hi, rfl⟩
      rwa [hon]
  rw [HammingWeight, HammingWeight, hs, Finset.card_map]

variable {A B C D G : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D] [Fintype G]
  [DecidableEq A] [DecidableEq B] [DecidableEq G]

theorem hammingWeight_placeRow (a : A) (w : Line B G) :
    HammingWeight (placeRow a w) = HammingWeight w := by
  let e : B × G ↪ Face A B G := ⟨fun p => (a, p), fun _ _ h => congrArg Prod.snd h⟩
  apply weight_of_extension e w _
  · rintro ⟨b, g⟩
    exact if_pos rfl
  · rintro ⟨a', b, g⟩ hp
    have ha : a' ≠ a := by
      intro he
      subst a'
      exact hp ⟨(b, g), rfl⟩
    exact if_neg ha

theorem hammingWeight_placeColumn (b : B) (w : Line A G) :
    HammingWeight (placeColumn b w) = HammingWeight w := by
  let e : A × G ↪ Face A B G := ⟨fun p => (p.1, b, p.2), fun _ _ h =>
    congrArg (fun q : Face A B G => (q.1, q.2.2)) h⟩
  apply weight_of_extension e w _
  · rintro ⟨a, g⟩
    exact if_pos rfl
  · rintro ⟨a, b', g⟩ hp
    have hb : b' ≠ b := by
      intro he
      subst b'
      exact hp ⟨(a, g), rfl⟩
    exact if_neg hb

namespace IdentifiedEndpoints

variable {T : Bool → Line A G →ₗ[Bit] Line C G} (S : IdentifiedEndpoints T)

theorem exists_ne_zero_on_free (w : (endpointLineCode T).carrier) (hw : w.val ≠ 0) :
    ∃ (a : S.separated.freeLabels) (g : G), w.val (a.val, g) ≠ 0 := by
  by_contra! h
  have hz : S.completeLine.symm w = 0 := by
    funext ⟨a, g⟩
    exact h a g
  have he : w = 0 := S.completeLine.symm.injective (hz.trans (map_zero _).symm)
  exact hw (congrArg Subtype.val he)

end IdentifiedEndpoints

private theorem wordPairing_row_unitColumn
    {T : Bool → Line A G →ₗ[Bit] Line C G} (S : IdentifiedEndpoints T)
    (a : S.separated.freeLabels) (b : B) (g : G) (w : Line B G) :
    wordPairing (placeRow a.val w) (placeColumn b (S.completeLine (Pi.single (a, g) 1)).val) =
      w (b, g) := by
  rw [wordPairing_row_column]
  simp only [IdentifiedEndpoints.completeLine_apply_free, Pi.single_apply, Prod.mk.injEq,
    true_and, mul_ite, mul_zero, mul_one, Finset.sum_ite_eq', Finset.mem_univ, if_true]

private theorem wordPairing_unitRow_column
    {U : Bool → Line B G →ₗ[Bit] Line D G} (S : IdentifiedEndpoints U)
    (a : A) (b : S.separated.freeLabels) (g : G) (w : Line A G) :
    wordPairing (placeRow a (S.completeLine (Pi.single (b, g) 1)).val) (placeColumn b.val w) =
      w (a, g) := by
  rw [wordPairing_row_column]
  simp only [IdentifiedEndpoints.completeLine_apply_free, Pi.single_apply, Prod.mk.injEq,
    true_and, ite_mul, zero_mul, one_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true]

variable {E F : Type} [Fintype E] [Fintype F] [Group G] [DecidableEq C] [DecidableEq D]
variable {L : PairedLabels A G} {R : PairedLabels B G} {H : Matrix C A Bit} {J : Matrix D B Bit}

namespace NativeNormalization

variable (N : NativeNormalization L R H J)
variable (KA : Module.Basis E Bit (LinearMap.ker H.mulVecLin))
  (KB : Module.Basis F Bit (LinearMap.ker J.mulVecLin))

theorem placeRow_nativeLogical (a : N.left.separated.freeLabels)
    (w : (endpointLineCode (R.rightEndpoint J)).carrier) (hw : w.val ≠ 0) :
    placeRow a.val w.val ∈ (parityCheckKernelCode (nativeZChecks L R H J KA)).carrier ∧
      placeRow a.val w.val ∉ (parityCheckRowCode (nativeXChecks L R H J KB)).carrier := by
  constructor
  · rw [← parityCheckRowCode_dual_eq_kernelCode, nativeZChecks_rowCode]
    exact placeRow_mem_zDual (L.leftEndpoint H) (R.rightEndpoint J) a.val w
  · intro ht
    obtain ⟨b, g, hb⟩ := N.right.exists_ne_zero_on_free w hw
    let v := N.left.completeLine (Pi.single (a, g) 1)
    have hv : placeColumn b.val v.val ∈ (parityCheckRowCode (nativeXChecks L R H J KB)).dual.carrier := by
      rw [nativeXChecks_rowCode]
      exact placeColumn_mem_xDual (L.leftEndpoint H) (R.rightEndpoint J) b.val v
    have he := (parityCheckRowCode (nativeXChecks L R H J KB)).dual_orthogonal ht hv
    exact hb ((wordPairing_row_unitColumn N.left a b.val g w.val).symm.trans he)

theorem placeColumn_nativeLogical (b : N.right.separated.freeLabels)
    (w : (endpointLineCode (L.leftEndpoint H)).carrier) (hw : w.val ≠ 0) :
    placeColumn b.val w.val ∈ (parityCheckKernelCode (nativeXChecks L R H J KB)).carrier ∧
      placeColumn b.val w.val ∉ (parityCheckRowCode (nativeZChecks L R H J KA)).carrier := by
  constructor
  · rw [← parityCheckRowCode_dual_eq_kernelCode, nativeXChecks_rowCode]
    exact placeColumn_mem_xDual (L.leftEndpoint H) (R.rightEndpoint J) b.val w
  · intro ht
    obtain ⟨a, g, ha⟩ := N.left.exists_ne_zero_on_free w hw
    let v := N.right.completeLine (Pi.single (b, g) 1)
    have hv : placeRow a.val v.val ∈ (parityCheckRowCode (nativeZChecks L R H J KA)).dual.carrier := by
      rw [nativeZChecks_rowCode]
      exact placeRow_mem_zDual (L.leftEndpoint H) (R.rightEndpoint J) a.val v
    have he := (parityCheckRowCode (nativeZChecks L R H J KA)).orthogonal_of_mem_dual hv ht
    exact ha ((wordPairing_unitRow_column N.right a.val b g w.val).symm.trans he)

theorem nativeX_distance_le_line (a : N.left.separated.freeLabels) {dX d : ℕ}
    (hX : CSSXLogicalMinimumDistance (nativeZChecks L R H J KA) (nativeXChecks L R H J KB) dX)
    (hd : MinimumDistance (endpointLineCode (R.rightEndpoint J)) d) : dX ≤ d := by
  obtain ⟨w, hw, hn, he, _⟩ := hd
  obtain ⟨_, _, _, _, hmin⟩ := hX
  obtain ⟨hk, hs⟩ := N.placeRow_nativeLogical KA KB a ⟨w, hw⟩ hn
  simpa only [hammingWeight_placeRow, he] using hmin _ hk hs

theorem nativeZ_distance_le_line (b : N.right.separated.freeLabels) {dZ d : ℕ}
    (hZ : CSSZLogicalMinimumDistance (nativeZChecks L R H J KA) (nativeXChecks L R H J KB) dZ)
    (hd : MinimumDistance (endpointLineCode (L.leftEndpoint H)) d) : dZ ≤ d := by
  obtain ⟨w, hw, hn, he, _⟩ := hd
  obtain ⟨_, _, _, _, hmin⟩ := hZ
  obtain ⟨hk, hs⟩ := N.placeColumn_nativeLogical KA KB b ⟨w, hw⟩ hn
  simpa only [hammingWeight_placeColumn, he] using hmin _ hk hs

private theorem freeLabel_nonempty {T : Bool → Line A G →ₗ[Bit] Line C G}
    (S : IdentifiedEndpoints T) (h : 2 * Fintype.card C < Fintype.card A) :
    Nonempty S.separated.freeLabels := by
  rw [← Fintype.card_pos_iff, Fintype.card_coe, SeparatedEndpoints.freeLabels,
    Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
    Finset.card_union_of_disjoint S.separated.disjoint, S.card_pivot, S.card_pivot, ← two_mul]
  exact Nat.sub_pos_of_lt h

include N in
/-- When both directions have free labels, completed unit slices exhibit
nontrivial logical classes of both types, so the two minima are attained. -/
theorem exists_sector_minimumDistances (hA : 2 * Fintype.card C < Fintype.card A)
    (hB : 2 * Fintype.card D < Fintype.card B) :
    ∃ dX dZ : ℕ,
      CSSXLogicalMinimumDistance (nativeZChecks L R H J KA) (nativeXChecks L R H J KB) dX ∧
      CSSZLogicalMinimumDistance (nativeZChecks L R H J KA) (nativeXChecks L R H J KB) dZ := by
  obtain ⟨a⟩ := freeLabel_nonempty N.left hA
  obtain ⟨b⟩ := freeLabel_nonempty N.right hB
  let x := N.right.completeLine (Pi.single (b, 1) 1)
  let z := N.left.completeLine (Pi.single (a, 1) 1)
  have hx : x.val ≠ 0 := by
    intro h
    have he := N.right.completeLine_apply_free (Pi.single (b, 1) 1) b 1
    change x.val (b.val, 1) = _ at he
    simp [h] at he
  have hz : z.val ≠ 0 := by
    intro h
    have he := N.left.completeLine_apply_free (Pi.single (a, 1) 1) a 1
    change z.val (a.val, 1) = _ at he
    simp [h] at he
  let P := nativeZChecks L R H J KA
  let Q := nativeXChecks L R H J KB
  have hxSub : (parityCheckRowCode Q).carrier ≤ (parityCheckKernelCode P).carrier := by
    rw [← parityCheckRowCode_dual_eq_kernelCode]
    apply (parityCheckRows_orthogonal_iff_rowCode_le_dual Q P).mp
    intro q p
    rw [wordPairing_apply, dotProduct_comm, ← wordPairing_apply]
    exact nativeChecks_orthogonal L R H J KA KB p q
  have hzSub : (parityCheckRowCode P).carrier ≤ (parityCheckKernelCode Q).carrier := by
    rw [← parityCheckRowCode_dual_eq_kernelCode]
    exact (parityCheckRows_orthogonal_iff_rowCode_le_dual P Q).mp (nativeChecks_orthogonal L R H J KA KB)
  obtain ⟨dX, hdX⟩ := exists_relativeMinimumDistance_of_exists_mem_not_mem _ _ hxSub
    ⟨placeRow a.val x.val, N.placeRow_nativeLogical KA KB a x hx⟩
  obtain ⟨dZ, hdZ⟩ := exists_relativeMinimumDistance_of_exists_mem_not_mem _ _ hzSub
    ⟨placeColumn b.val z.val, N.placeColumn_nativeLogical KA KB b z hz⟩
  exact ⟨dX, dZ, hdX, hdZ⟩

end NativeNormalization

end

end QLDPCEncoding
