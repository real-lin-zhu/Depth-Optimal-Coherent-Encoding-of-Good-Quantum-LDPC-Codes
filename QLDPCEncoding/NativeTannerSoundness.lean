import QLDPCEncoding.NativeTensorChecks
import QLDPCEncoding.TannerSoundness

/-!
# Native X and Z small-error soundness

The syndrome weights count the literal basis-indexed native check rows.
The reduced weights use the corresponding stabilizer row spans.
-/

namespace QLDPCEncoding.Tanner

open QEC.Coding QEC.Coding.LocallyMinimalDistance

noncomputable section

variable {A B C D E F G : Type} [Group G] [Fintype G] [DecidableEq G]
  [Fintype A] [Fintype B] [Fintype C] [Fintype D] [Fintype E] [Fintype F]
  [DecidableEq A] [DecidableEq B] [Nonempty A] [Nonempty B]
  (L : PairedLabels A G) (R : PairedLabels B G) (H : Matrix C A Bit) (J : Matrix D B Bit)
  (KA : Module.Basis E Bit (LinearMap.ker H.mulVecLin))
  (KB : Module.Basis F Bit (LinearMap.ker J.mulVecLin))

theorem nativeX_smallError_soundness (e : Bits (Face A B G)) {ρ lam : ℝ}
    (hΔ : Fintype.card B = Fintype.card A) (hρ : 0 < ρ) (hlam : 0 ≤ lam)
    (hL : WalkNormBound (leftSteps L) lam) (hR : WalkNormBound (rightSteps R) lam)
    (he : HasProductExpansion (parityCheckRowCode H.mulVecLin) (parityCheckKernelCode J.mulVecLin)
      (ρ * Fintype.card A)) (hγ : 0 < spectralMargin ρ lam) :
    let w : ℝ := cosetWeight HammingWeight (parityCheckRowCode (nativeXChecks L R H J KB)).carrier.toAddSubgroup e
    w ≤ (ρ * spectralMargin ρ lam / (4 * Fintype.card A * quadraticCoefficient ρ (Fintype.card A))) *
        ((Fintype.card A : ℝ) ^ 2 * Fintype.card G) →
      w ≤ (Fintype.card A : ℝ) ^ 2 * (1 + 2 * (4 * ρ + 8) / spectralMargin ρ lam) *
        HammingWeight (nativeZChecks L R H J KA e) := by
  let P := nativeZChecks L R H J KA
  let Q := nativeXChecks L R H J KB
  have hzero : (parityCheckRowCode Q).carrier ≤ LinearMap.ker P := by
    change (parityCheckRowCode Q).carrier ≤ (parityCheckKernelCode P).carrier
    rw [← parityCheckRowCode_dual_eq_kernelCode]
    apply (parityCheckRows_orthogonal_iff_rowCode_le_dual Q P).mp
    intro q p
    rw [wordPairing_apply, dotProduct_comm, ← wordPairing_apply]
    exact nativeChecks_orthogonal L R H J KA KB p q
  refine small_error_soundness_of_checks L R true P (fun k => (!k.1, k.1, k.2.2.2))
    e hΔ hρ hlam hL hR he hγ hzero ?_ ?_
  · intro u v hv hz
    rcases v with ⟨i, j, g⟩
    have hij : i = !j := by cases i <;> cases j <;> simp_all [vertexColor]
    subst i
    exact restrictCorner_of_nativeZ_zero L R H J KA (!j, j, g) hv u (fun k d => hz (j, k, d, g) rfl)
  · intro v hv z hz
    exact extendCorner_mem_nativeXRows L R H J KB v (Bool.eq_false_of_not_eq_true hv) hz

theorem nativeZ_smallError_soundness (e : Bits (Face A B G)) {ρ lam : ℝ}
    (hΔ : Fintype.card B = Fintype.card A) (hρ : 0 < ρ) (hlam : 0 ≤ lam)
    (hL : WalkNormBound (leftSteps L) lam) (hR : WalkNormBound (rightSteps R) lam)
    (he : HasProductExpansion (parityCheckKernelCode H.mulVecLin) (parityCheckRowCode J.mulVecLin)
      (ρ * Fintype.card A)) (hγ : 0 < spectralMargin ρ lam) :
    let w : ℝ := cosetWeight HammingWeight (parityCheckRowCode (nativeZChecks L R H J KA)).carrier.toAddSubgroup e
    w ≤ (ρ * spectralMargin ρ lam / (4 * Fintype.card A * quadraticCoefficient ρ (Fintype.card A))) *
        ((Fintype.card A : ℝ) ^ 2 * Fintype.card G) →
      w ≤ (Fintype.card A : ℝ) ^ 2 * (1 + 2 * (4 * ρ + 8) / spectralMargin ρ lam) *
        HammingWeight (nativeXChecks L R H J KB e) := by
  let P := nativeZChecks L R H J KA
  let Q := nativeXChecks L R H J KB
  have hzero : (parityCheckRowCode P).carrier ≤ LinearMap.ker Q := by
    change (parityCheckRowCode P).carrier ≤ (parityCheckKernelCode Q).carrier
    rw [← parityCheckRowCode_dual_eq_kernelCode]
    exact (parityCheckRows_orthogonal_iff_rowCode_le_dual P Q).mp (nativeChecks_orthogonal L R H J KA KB)
  refine small_error_soundness_of_checks L R false Q (fun k => (k.1, k.1, k.2.2.2))
    e hΔ hρ hlam hL hR he hγ hzero ?_ ?_
  · intro u v hv hz
    rcases v with ⟨i, j, g⟩
    have hij : i = j := by cases i <;> cases j <;> simp_all [vertexColor]
    subst i
    exact restrictCorner_of_nativeX_zero L R H J KB (j, j, g) hv u (fun c f => hz (j, c, f, g) rfl)
  · intro v hv z hz
    exact extendCorner_mem_nativeZRows L R H J KA v (Bool.eq_true_of_not_eq_false hv) hz

end

end QLDPCEncoding.Tanner
