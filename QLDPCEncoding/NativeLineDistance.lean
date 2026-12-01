import QLDPCEncoding.ExpanderEdgeCode
import QLDPCEncoding.LabelledLine
import QLDPCEncoding.NativeEndpointRank
import QLDPCEncoding.OppositeRegular
import QEC.Coding.QuantumTanner.RobustnessTransport

/-!
# Classical distance on the native labelled lines

The shifted local word differs from the Cayley-edge restriction by the
inverse-label permutation. Address inversion transports the left line
to the corresponding right line without changing its weight.
-/

namespace QLDPCEncoding

open QEC.Coding QEC.Coding.QuantumTanner

noncomputable section

variable {A C G : Type} [Group G] [Fintype A] [Nonempty A] [Fintype G] [DecidableEq G]
  (L : PairedLabels A G) (H : Matrix C A Bit)

private theorem rightEndpoint_edgeLocal (i : Bool) (z : Line A G) (g : G) :
    (fun c => L.rightEndpoint H i z (c, g)) = H.mulVecLin
      (fun a => cayleyEdgeLocal L.generator i g z (if i then L.inverse a else a)) := by
  rw [L.rightEndpoint_view]
  cases i
  · rfl
  · have he (a : A) : L.rightOrientation true (a, g) = (L.inverse a, g * L.generator a) := by simp
    funext c
    change H.mulVecLin (fun a => z (L.rightOrientation true (a, g))) c = _
    simp only [he]
    change H.mulVecLin (fun a => z (L.inverse a, g * L.generator a)) c =
      H.mulVecLin (fun a => z (L.inverse a, g * (L.generator (L.inverse a))⁻¹)) c
    simp only [L.generator_inverse, inv_inv]

/-- The manuscript's distance estimate for a right native line. -/
theorem nativeRightLine_distance {δ lam : ℝ} (hδ : 0 < δ) (hlam : 0 ≤ lam)
    (hwalk : WalkNormBound (fun a => Equiv.mulRight (L.generator a)) lam)
    (hlocal : ∀ x : Bits A, H.mulVecLin x = 0 → x ≠ 0 → δ * Fintype.card A ≤ (HammingWeight x : ℝ))
    (z : Line A G) (hz : ∀ i, L.rightEndpoint H i z = 0) (hne : z ≠ 0) :
    δ * (δ - lam) * Fintype.card A * Fintype.card G ≤ (HammingWeight z : ℝ) := by
  refine cayleyEdgeWord_distance L.generator hδ hlam hwalk z ?_ hne
  intro b g hactive
  let p := cayleyEdgeLocal L.generator b g z
  let e : Equiv.Perm A := if b then L.inverse else Equiv.refl A
  have he : (fun a => p (if b then L.inverse a else a)) = p ∘ e := by
    cases b <;> rfl
  have hzero : H.mulVecLin (p ∘ e) = 0 := by
    rw [← he, ← rightEndpoint_edgeLocal L H b z g, hz b]
    rfl
  have hne' : p ∘ e ≠ 0 := by
    intro h
    apply hactive
    funext a
    obtain ⟨b, rfl⟩ := e.surjective a
    exact congrFun h b
  have hd := hlocal _ hzero hne'
  rw [show HammingWeight (p ∘ e) = HammingWeight p from hammingWeight_comp_equiv e p] at hd
  exact hd

private theorem reverseTranslations_walk (f : G → ℝ) :
    walkAverage (fun a => Equiv.mulRight (L.reverseTranslations.generator a)) f =
      walkAverage (fun a => Equiv.mulRight (L.generator a)) f := by
  funext g
  unfold walkAverage
  congr 1
  change (∑ a, f (g * (L.generator a)⁻¹)) = ∑ a, f (g * L.generator a)
  have he := Equiv.sum_comp L.inverse (fun a => f (g * L.generator a))
  simpa only [L.generator_inverse] using he

private theorem reverseAddress_rightEndpoint (i : Bool) (z : Line A G) (c : C) (g : G) :
    L.reverseTranslations.rightEndpoint H i (reverseAddress z) (c, g) = L.leftEndpoint H i z (c, g⁻¹) := by
  rw [PairedLabels.rightEndpoint_view, L.leftEndpoint_view]
  change H.mulVecLin (fun a => reverseAddress z (L.reverseTranslations.rightOrientation i (a, g))) c =
    H.mulVecLin (fun a => z (L.leftOrientation i (a, g⁻¹))) c
  apply congrArg (fun w : Bits A => H.mulVecLin w c)
  funext a
  cases i <;> simp [PairedLabels.reverseTranslations, reverseAddress_apply, mul_inv_rev]

/-- The left native line inherits the same estimate under address inversion. -/
theorem nativeLeftLine_distance {δ lam : ℝ} (hδ : 0 < δ) (hlam : 0 ≤ lam)
    (hwalk : WalkNormBound (fun a => Equiv.mulRight (L.generator a)) lam)
    (hlocal : ∀ x : Bits A, H.mulVecLin x = 0 → x ≠ 0 → δ * Fintype.card A ≤ (HammingWeight x : ℝ))
    (z : Line A G) (hz : ∀ i, L.leftEndpoint H i z = 0) (hne : z ≠ 0) :
    δ * (δ - lam) * Fintype.card A * Fintype.card G ≤ (HammingWeight z : ℝ) := by
  let y := reverseAddress z
  have hwalk' : WalkNormBound (fun a => Equiv.mulRight (L.reverseTranslations.generator a)) lam := by
    intro f hf
    rw [reverseTranslations_walk L f]
    exact hwalk f hf
  have hy (i : Bool) : L.reverseTranslations.rightEndpoint H i y = 0 := by
    funext ⟨c, g⟩
    exact (reverseAddress_rightEndpoint L H i z c g).trans (congrFun (hz i) (c, g⁻¹))
  have hyne : y ≠ 0 := fun h => hne (reverseAddress.injective (h.trans (map_zero reverseAddress).symm))
  have h := nativeRightLine_distance L.reverseTranslations H hδ hlam hwalk' hlocal y hy hyne
  have hw : HammingWeight y = HammingWeight z := hammingWeight_comp_equiv ((Equiv.refl A).prodCongr (Equiv.inv G)) z
  rw [hw] at h
  exact h

end

end QLDPCEncoding
