import QLDPCEncoding.CayleyEdgeExpansion
import QLDPCEncoding.InverseTransferSpread
import QLDPCEncoding.NativePivotSmallSetExpansion
import QLDPCEncoding.NativeInverseBoundsFamily

/-!
# Expansion of the selected shifts of the native inverse
-/

namespace QLDPCEncoding

open QEC.Coding

noncomputable section

namespace SystematicNativePivot

variable {A J G : Type} [Group G] [Fintype A] [Fintype J] [Fintype G]
  [DecidableEq A] [DecidableEq J] [DecidableEq G]
  {L : PairedLabels A G} {H : Matrix J A Bit}

/-- Index and ordinary edge expansion for a literal selected subgroup. -/
def HasSelectedPivotExpansion (P : SystematicNativePivot L H) (base : P.selectedPivotLabels) (δ ε : ℝ) : Prop :=
  let K := P.selectedPivotSubgroup base
  let _ : Fintype K := Fintype.ofFinite _
  (K.index : ℝ) ≤ (1 + (Fintype.card J : ℝ) * nativeFreeLoadWeight (Fintype.card A) (Fintype.card J)) / δ ∧
    HasCayleyEdgeExpansion (P.selectedPivotGenerators base) ε

end SystematicNativePivot

/-- Both orientations and every choice of systematic minors have one
edge expansion constant at fixed local sizes and distance scale. -/
theorem exists_uniform_nativeSelectedPivotExpansion {degree rows : ℕ} {δ : ℝ}
    (hRows : 0 < rows) (hFree : 2 * rows < degree) (hδ : 0 < δ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ {A J G : Type} [Group G] [Fintype A] [Fintype J] [Fintype G]
      [DecidableEq A] [DecidableEq J] [DecidableEq G]
      {L : PairedLabels A G} {H : Matrix J A Bit} (P : SystematicNativePivot L H),
      Fintype.card A = degree → Fintype.card J = rows →
      ∀ (side : PivotSide), NativePivotScales P side δ → 4 ≤ δ * (Fintype.card G : ℝ) →
        ∀ base : P.selectedPivotLabels, P.HasSelectedPivotExpansion base δ ε := by
  obtain ⟨ell, θ, η, hEll, hv, hθ, hHalf, hη, hBin, hTheta, hηDef⟩ := exists_nativePivot_smallSetScales hRows hFree hδ
  obtain ⟨γ, hγ, hUpgrade⟩ := exists_uniform_CayleyExpansion_of_smallSets hθ hHalf hη
  refine ⟨γ / 2, half_pos hγ, ?_⟩
  intro A J G _ _ _ _ _ _ _ L H P hA hJ side S hLarge base
  let K := P.selectedPivotSubgroup base
  let : Fintype K := Fintype.ofFinite _
  let D := P.selectedPivotGenerators base
  have hSmall : HasSmallCayleyExpansion D θ η := by
    intro B hSize
    by_cases hB : B.Nonempty
    · exact P.selectedPivot_smallSetExpansion base side S hLarge hEll
        (by simpa only [hA, hJ] using hv) hθ.le (by simpa only [hA, hJ] using hBin)
        (by simpa only [hA, hJ] using hTheta) (by simpa only [hA, hJ] using hηDef) B hB hSize
    · simp [Finset.not_nonempty_iff_eq_empty.mp hB]
  exact ⟨P.selectedPivotSubgroup_index_le side S base,
    hasCayleyEdgeExpansion_of_directed D (fun _ hs => P.selectedPivotGenerators_inv_mem base hs)
      (hUpgrade K D (P.selectedPivotGenerators_closure base) hSmall)⟩

/-- The classical line-distance hypothesis alone gives the same uniform
edge bound for all pivots. -/
theorem exists_uniform_nativeSelectedPivotExpansion_of_line_bounds {degree rows : ℕ} {δ : ℝ}
    (hRows : 0 < rows) (hFree : 2 * rows < degree) (hδ : 0 < δ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ {A J G : Type} [Group G] [Fintype A] [Fintype J] [Fintype G]
      [DecidableEq A] [DecidableEq J] [DecidableEq G]
      {L : PairedLabels A G} {H : Matrix J A Bit} (P : SystematicNativePivot L H),
      Fintype.card A = degree → Fintype.card J = rows → ∀ (side : PivotSide),
        (∀ x : Line A G, (∀ i, side.linear (endpointBlock L H i) x = 0) → x ≠ 0 →
          δ * Fintype.card A * Fintype.card G ≤ (HammingWeight x : ℝ)) →
        4 ≤ δ * (Fintype.card G : ℝ) → ∀ base : P.selectedPivotLabels, P.HasSelectedPivotExpansion base δ ε := by
  obtain ⟨ε, hε, hUniform⟩ := exists_uniform_nativeSelectedPivotExpansion hRows hFree hδ
  refine ⟨ε, hε, ?_⟩
  intro A J G _ _ _ _ _ _ _ L H P hA hJ side hLine
  have hFree' : 2 * Fintype.card J < Fintype.card A := by simpa only [hA, hJ] using hFree
  exact hUniform P hA hJ side ⟨by simpa only [hJ] using hRows, hFree', hδ,
    P.inverseSystematicDistance_of_line_bound side hFree' hLine⟩

section Family

variable {I : Type} [Fintype I] [Nonempty I]
  (H : ℕ → Type) [∀ t, Group (H t)] [seedFintype : ∀ t, Fintype (H t)]

def HasNativeSelectedPivotExpansionFamily (s : ∀ t, I → H t) (rate : ℝ) : Prop :=
  ∃ (k₀ : ℕ) (P : Bits (AmplifiedSeedLabel I k₀) →ₗ[Bit] Bits (AmplifiedSeedCheck I k₀)) (k₁ m r : ℕ),
    let A := Bool × ExtensionPairIndex I k₀ k₁ m
    let _ : DecidableEq A := Classical.decEq _
    let degree := Fintype.card A
    ∃ (F J : Matrix (Fin r) A Bit) (distance ε : ℝ),
      let δ := distance * degree
      0 < distance ∧ 0 < ε ∧ ∀ t : ℕ,
        let s₀ := (pairedPowerLabels (s t) k₀ 95).generator
        let G := CayleyEdgeExtension s₀ P
        let _ : Fintype G := cayleyEdgeExtensionFintype s₀ P
        let _ : DecidableEq G := Classical.decEq _
        let L := pairedPowerLabels (cayleyExtensionLazyGenerator s₀ P) k₁ m
        let KA := Module.finBasis Bit F.mulVecLin.ker
        let KB := Module.finBasis Bit J.mulVecLin.ker
        @Fintype.card (H t) (seedFintype t) ≤ Fintype.card G ∧
          HasGoodLogarithmicNativeCode L L F J KA KB rate distance ∧
          (4 ≤ δ * (Fintype.card G : ℝ) →
            ∀ (left : SystematicNativePivot L F) (right : SystematicNativePivot L.reverseTranslations J)
              (leftBase : left.selectedPivotLabels) (rightBase : right.selectedPivotLabels),
              left.HasSelectedPivotExpansion leftBase δ ε ∧ right.HasSelectedPivotExpansion rightBase δ ε)

set_option maxHeartbeats 1200000 in
theorem nativeSelectedPivotExpansionFamily_of_inverseBounds (s : ∀ t, I → H t) (rate : ℝ)
    (h : HasNativeInverseBoundsFamily H s rate) : HasNativeSelectedPivotExpansionFamily H s rate := by
  classical
  obtain ⟨k₀, P, k₁, m, r, F, J, distance, _, hd, hRows, hFree, _, _, _, hFam⟩ := h
  let A := Bool × ExtensionPairIndex I k₀ k₁ m
  let : DecidableEq A := Classical.decEq _
  let δ := distance * (Fintype.card A : ℝ)
  have hδ : 0 < δ := mul_pos hd (by exact_mod_cast Fintype.card_pos)
  obtain ⟨ε, hε, hUniform⟩ := exists_uniform_nativeSelectedPivotExpansion hRows hFree hδ
  refine ⟨k₀, P, k₁, m, r, F, J, distance, ε, hd, hε, fun t => ?_⟩
  let s₀ := (pairedPowerLabels (s t) k₀ 95).generator
  let G := CayleyEdgeExtension s₀ P
  let : Fintype G := cayleyEdgeExtensionFintype s₀ P
  let : DecidableEq G := Classical.decEq _
  obtain ⟨hSize, hCode, hScales⟩ := hFam t
  refine ⟨hSize, hCode, fun hLarge left right leftBase rightBase => ?_⟩
  obtain ⟨hLeft, hRight⟩ := hScales left right
  exact ⟨hUniform left rfl (Fintype.card_fin r) .left hLeft hLarge leftBase,
    hUniform right rfl (Fintype.card_fin r) .right hRight hLarge rightBase⟩

end Family

namespace CongruenceSeed

theorem slThree_exists_nativeSelectedPivotExpansionFamily (rate : ℝ) (hRate0 : 0 < rate) (hRate1 : rate < 1) :
    HasNativeSelectedPivotExpansionFamily (Group (Fin 3)) slThreeLazyGenerator rate :=
  nativeSelectedPivotExpansionFamily_of_inverseBounds (Group (Fin 3)) slThreeLazyGenerator rate
    (slThree_exists_nativeInverseBoundsFamily rate hRate0 hRate1)

end CongruenceSeed

end

end QLDPCEncoding
