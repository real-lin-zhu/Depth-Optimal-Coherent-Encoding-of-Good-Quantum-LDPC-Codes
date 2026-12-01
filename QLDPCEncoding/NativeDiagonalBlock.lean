import QLDPCEncoding.DiagonalLocalChoice
import QLDPCEncoding.NativeInverseOrder
import QLDPCEncoding.NativeLogarithmicEncoding
import QLDPCEncoding.PermutationProductObstruction

/-!
# The native block with good lines and short quantum logicals
-/

namespace QLDPCEncoding

open QEC.Coding QEC.Coding.PauliSymplectic QEC.Coding.StabilizerCode Tanner

noncomputable section

section LineDimension

variable {A C G : Type} [Fintype A] [Fintype C] [Fintype G] [DecidableEq A]

/-- The two identified endpoint sets remove exactly two local row
counts from the label dimension of the classical line. -/
theorem IdentifiedEndpoints.finrank_lineCode {T : Bool → Line A G →ₗ[Bit] Line C G}
    (S : IdentifiedEndpoints T) :
    Module.finrank Bit (endpointLineCode T).carrier = (Fintype.card A - 2 * Fintype.card C) * Fintype.card G := by
  have h : Fintype.card S.separated.freeLabels = Fintype.card A - 2 * Fintype.card C := by
    rw [Fintype.card_coe, SeparatedEndpoints.freeLabels,
      Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
      Finset.card_union_of_disjoint S.separated.disjoint, S.card_pivot, S.card_pivot, ← two_mul]
  calc
    _ = Module.finrank Bit (Line S.separated.freeLabels G) := S.completeLine.finrank_eq.symm
    _ = _ := by rw [Module.finrank_fintype_fun_eq_card, Fintype.card_prod, h]

end LineDimension

private theorem quarter_rows_rates (degree rows g : ℕ) (hr : rows = degree / 4) :
    degree ^ 2 * g ≤ 4 * ((degree - 2 * rows) ^ 2 * g) ∧
      degree * g ≤ 2 * ((degree - 2 * rows) * g) := by
  let f := degree - 2 * rows
  have h : degree ≤ 2 * f := by dsimp only [f]; omega
  refine ⟨?_, (Nat.mul_le_mul_right g h).trans_eq (by ring)⟩
  calc
    _ ≤ ((2 * f) * (2 * f)) * g := by
      simpa only [pow_two] using Nat.mul_le_mul_right g (Nat.mul_le_mul h h)
    _ = _ := by dsimp only [f]; ring

variable {A C E F G : Type} [Group G] [Nonempty A]
  [Fintype A] [Fintype C] [Fintype E] [Fintype F] [Fintype G]
  [DecidableEq A] [DecidableEq C] [DecidableEq G]
  (L : PairedLabels A G) (H J : Matrix C A Bit)
  (KA : Module.Basis E Bit (LinearMap.ker H.mulVecLin))
  (KB : Module.Basis F Bit (LinearMap.ker J.mulVecLin))

/-- The rates, line distances, short logicals, expansion obstruction
and inverse bounds all refer to the same literal checks. -/
def HasNativeInverseLabelBlock (δ : ℝ) : Prop :=
  let degree := Fintype.card A
  let rows := Fintype.card C
  let g := Fintype.card G
  let free := degree - 2 * rows
  let P := nativeZChecks L L H J KA
  let Q := nativeXChecks L L H J KB
  let periodBound := 2 + 4 * rows * Nat.log 2 g
  HasLogarithmicNativeEncoder L L H J KA KB ∧
    degree ^ 2 * g ≤ 4 * (free ^ 2 * g) ∧ degree * g ≤ 2 * (free * g) ∧
    Module.finrank Bit (endpointLineCode (L.leftEndpoint H)).carrier = free * g ∧
    Module.finrank Bit (endpointLineCode (L.rightEndpoint J)).carrier = free * g ∧
    ((∀ x : Line A G, (∀ i, L.leftEndpoint H i x = 0) → x ≠ 0 → δ * degree * g ≤ (HammingWeight x : ℝ)) ∧
      (∀ x : Line A G, (∀ i, L.rightEndpoint J i x = 0) → x ≠ 0 → δ * degree * g ≤ (HammingWeight x : ℝ))) ∧
    (∃ dX dZ : ℕ, CSSXLogicalMinimumDistance P Q dX ∧ CSSZLogicalMinimumDistance P Q dZ ∧ dX ≤ degree ∧ dZ ≤ degree) ∧
    (∀ ρ : ℝ, 0 ≤ ρ →
      (HasProductExpansion (parityCheckRowCode H.mulVecLin) (parityCheckKernelCode J.mulVecLin) (ρ * degree) →
        ρ ≤ 1 / (degree : ℝ)) ∧
      (HasProductExpansion (parityCheckKernelCode H.mulVecLin) (parityCheckRowCode J.mulVecLin) (ρ * degree) →
        ρ ≤ 1 / (degree : ℝ))) ∧
    ∀ (left : SystematicNativePivot L H) (right : SystematicNativePivot L.reverseTranslations J),
      (NativePivotScales left .left δ ∧ 0 < left.nativeInverseOrder ∧ left.nativeInverseOrder ≤ periodBound) ∧
      (NativePivotScales right .right δ ∧ 0 < right.nativeInverseOrder ∧ right.nativeInverseOrder ≤ periodBound)

set_option maxHeartbeats 1000000 in
theorem nativeInverseLabelBlock_of_localData
    (hRel : (parityCheckRowCode J.mulVecLin).carrier =
      (parityCheckRowCode H.mulVecLin).carrier.map (inverseLabelEquiv L).toLinearMap)
    (hQuarter : Fintype.card C = Fintype.card A / 4) (hRows : 0 < Fintype.card C)
    (hDim : 2 * Fintype.card C < Fintype.card A)
    (hH : Function.Surjective (augmentedEndpointStack L H).mulVec)
    (hJ : Function.Surjective (augmentedEndpointStack L J).mulVec)
    (hG : IsPGroup 2 G) (E : Subgroup G) (hE : ∀ e : E, e ^ 2 = 1)
    (hIndex : Nat.card (G ⧸ E) ≤ Nat.log 2 (Nat.card G))
    {η lam : ℝ} (hη : 0 < η) (hlam : 0 ≤ lam) (hGap : lam < η / 2)
    (hWalk : WalkNormBound (fun a => Equiv.mulRight (L.generator a)) lam)
    (hLocal : HasRelativeKernelDistance H η) :
    HasNativeInverseLabelBlock L H J KA KB (η * (η - lam)) := by
  have hδ : 0 < η * (η - lam) := mul_pos hη (by linarith)
  obtain ⟨hQuantumRate, hLineRate⟩ := quarter_rows_rates (Fintype.card A) (Fintype.card C) (Fintype.card G) hQuarter
  obtain ⟨N⟩ := exists_nativeNormalization L L H J hG hH hJ
  have hLines := inverseLabel_line_distances L H J hRel hη hlam hWalk hLocal
  refine ⟨exists_logarithmic_nativeEncoder L L H J KA KB hG E hE hIndex hH hJ, hQuantumRate, hLineRate,
    N.left.finrank_lineCode, N.right.finrank_lineCode, hLines, inverseLabel_short_logicals L H J KA KB hRel hDim hDim,
    fun _ hρ => inverseLabel_productExpansion_bound L H J hRel hρ, fun left right => ?_⟩
  have hLeft := left.inverseSystematicDistance_of_line_bound .left hDim
    (δ := η * (η - lam)) (fun x hx hn => hLines.1 x (fun i => by
      funext ⟨c, g⟩
      exact (regularLine_endpointBlock_apply L H i x c g).symm.trans (congrFun (hx i) (c, g))) hn)
  have hRight := right.inverseSystematicDistance_of_line_bound .right hDim
    (δ := η * (η - lam)) (fun x hx hn => hLines.2 x (fun i => by
      rw [rightEndpoint_eq_regularBlock]
      exact hx i) hn)
  exact ⟨⟨⟨hRows, hDim, hδ, hLeft⟩, left.nativeInverseOrder_pos_and_le hG E hE hIndex⟩,
    ⟨⟨hRows, hDim, hδ, hRight⟩, right.nativeInverseOrder_pos_and_le hG E hE hIndex⟩⟩

end

end QLDPCEncoding
