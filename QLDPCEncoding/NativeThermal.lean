import QLDPCEncoding.NativeCompatibility
import QLDPCEncoding.NativeGibbs
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# The Gibbs state for the original labelled check Hamiltonian

The number of literal syndrome coordinates plus the number of free sites
equals the size of the physical block. The Gibbs probabilities refer to
the tensor-basis rows at their original addresses.
-/

namespace QLDPCEncoding

open QEC.Coding QEC.Coding.CSSGibbs QEC.Coding.PauliSymplectic QEC.Semantics
  QEC.Semantics.ThermalEncoding

noncomputable section

private theorem kernelBasis_card {A C E : Type} [Fintype A] [Fintype C] [Fintype E]
    (H : Matrix C A Bit) (K : Module.Basis E Bit (LinearMap.ker H.mulVecLin))
    (hH : Function.Surjective H.mulVecLin) : Fintype.card E = Fintype.card A - Fintype.card C := by
  have h := LinearMap.finrank_range_add_finrank_ker H.mulVecLin
  rw [LinearMap.range_eq_top.mpr hH, finrank_top, Module.finrank_eq_card_basis K,
    Module.finrank_fintype_fun_eq_card, Module.finrank_fintype_fun_eq_card] at h
  omega

private theorem two_pivots_card_le {A G : Type} [Fintype A] [DecidableEq A]
    (S : SeparatedEndpoints A G) (r : ℕ) (h : ∀ i, (S.pivot i).card = r) :
    2 * r ≤ Fintype.card A := by
  have he : (S.pivot false ∪ S.pivot true).card ≤ Fintype.card A := Finset.card_le_univ _
  rwa [Finset.card_union_of_disjoint S.disjoint, h false, h true, ← two_mul] at he

variable {A B C D E F G : Type} [Group G]
  [Fintype A] [Fintype B] [Fintype C] [Fintype D] [Fintype E] [Fintype F] [Fintype G]
  [DecidableEq A] [DecidableEq B] [DecidableEq C] [DecidableEq D] [DecidableEq G]
variable {L : PairedLabels A G} {R : PairedLabels B G} {H : Matrix C A Bit} {J : Matrix D B Bit}

namespace NativeNormalization

variable (N : NativeNormalization L R H J)

include N in
theorem nativeXChecks_card (KB : Module.Basis F Bit (LinearMap.ker J.mulVecLin)) :
    Fintype.card (Bool × Face C F G) =
      2 * Fintype.card C * (Fintype.card B - Fintype.card D) * Fintype.card G := by
  have hJ : Function.Surjective J.mulVecLin := by
    intro s
    obtain ⟨x, hx⟩ := N.right.endpoint_surjective false (fun p => s p.1)
    exact ⟨fun b => x (b, 1), funext fun d => congrFun hx (d, 1)⟩
  simp [Fintype.card_prod, kernelBasis_card J KB hJ, mul_assoc]

include N in
theorem nativeZChecks_card (KA : Module.Basis E Bit (LinearMap.ker H.mulVecLin)) :
    Fintype.card (Bool × Face E D G) =
      2 * (Fintype.card A - Fintype.card C) * Fintype.card D * Fintype.card G := by
  have hH : Function.Surjective H.mulVecLin := by
    intro s
    obtain ⟨x, hx⟩ := N.left.endpoint_surjective false (fun p => s p.1)
    exact ⟨fun a => x (a, 1), funext fun c => congrFun hx (c, 1)⟩
  simp [Fintype.card_prod, kernelBasis_card H KA hH, mul_assoc]

theorem nativeChecks_card_add_free (KA : Module.Basis E Bit (LinearMap.ker H.mulVecLin))
    (KB : Module.Basis F Bit (LinearMap.ker J.mulVecLin)) :
    Fintype.card (Bool × Face E D G) + Fintype.card (Bool × Face C F G) +
      Nat.card (FreeSites (N.left.separated.xFixed N.right.separated)
        (N.left.separated.zFixed N.right.separated)) = Fintype.card (Face A B G) := by
  rw [N.nativeZChecks_card KA, N.nativeXChecks_card KB, N.card_free]
  have hA := two_pivots_card_le N.left.separated _ N.left.card_pivot
  have hB := two_pivots_card_le N.right.separated _ N.right.card_pivot
  let a := Fintype.card A - 2 * Fintype.card C
  let b := Fintype.card B - 2 * Fintype.card D
  have ha : a + 2 * Fintype.card C = Fintype.card A := Nat.sub_add_cancel hA
  have hb : b + 2 * Fintype.card D = Fintype.card B := Nat.sub_add_cancel hB
  have hFA : Fintype.card A - Fintype.card C = a + Fintype.card C := by omega
  have hFB : Fintype.card B - Fintype.card D = b + Fintype.card D := by omega
  change 2 * (Fintype.card A - Fintype.card C) * Fintype.card D * Fintype.card G +
    2 * Fintype.card C * (Fintype.card B - Fintype.card D) * Fintype.card G +
      a * b * Fintype.card G = _
  rw [hFA, hFB]
  calc
    _ = (a + 2 * Fintype.card C) * ((b + 2 * Fintype.card D) * Fintype.card G) := by ring
    _ = _ := by rw [ha, hb, Fintype.card_prod, Fintype.card_prod]

theorem nativeSector_multiplicity (KA : Module.Basis E Bit (LinearMap.ker H.mulVecLin))
    (KB : Module.Basis F Bit (LinearMap.ker J.mulVecLin)) :
    CSSGibbs.multiplicity (nativeZChecks L R H J KA) (nativeXChecks L R H J KB) =
      2 ^ Nat.card (FreeSites (N.left.separated.xFixed N.right.separated)
        (N.left.separated.zFixed N.right.separated)) := by
  have hc := N.nativeChecks_card_add_free KA KB
  rw [CSSGibbs.multiplicity, checkRank_of_surjective _ (N.nativeZChecks_surjective KA),
    checkRank_of_surjective _ (N.nativeXChecks_surjective KB)]
  congr 1
  omega

variable [DecidableEq E] [DecidableEq F]

include N in
/-- Exact Gibbs preparation on the literal checks with the manuscript's energy
per violated check and independent input probabilities. -/
theorem nativeGibbs_labelled (KA : Module.Basis E Bit (LinearMap.ker H.mulVecLin))
    (KB : Module.Basis F Bit (LinearMap.ker J.mulVecLin)) (β : ℝ) :
    let P := nativeZChecks L R H J KA
    let Q := nativeXChecks L R H J KB
    let gap : (Bool × Face E D G) ⊕ (Bool × Face C F G) → ℝ := Sum.elim
      (fun _ => Fintype.card (Face A B G) / (2 * (Fintype.card (Bool × Face E D G) : ℝ)))
      (fun _ => Fintype.card (Face A B G) / (2 * (Fintype.card (Bool × Face C F G) : ℝ)))
    let horth := nativeChecks_orthogonal L R H J KA KB
    let hP := N.nativeZChecks_surjective KA
    let hQ := N.nativeXChecks_surjective KB
    let exponential := (NormedSpace.exp ((-β : ℂ) • LinearMap.toContinuousLinearMap
      (nativeHamiltonian P Q gap))).toLinearMap
    (prepareThermalLabels P Q horth hP hQ gap β).toOperator =
      ((LinearMap.trace ℂ (Qubit.QubitRegister (Face A B G)) exponential).re : ℂ)⁻¹ • exponential := by
  exact prepareThermalLabels_normalized_exp _ _ _ _ _ _ β

end NativeNormalization

end

end QLDPCEncoding
