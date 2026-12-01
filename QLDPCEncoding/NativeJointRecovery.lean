import QLDPCEncoding.CSSReducedWeight
import QLDPCEncoding.NativeTannerRecovery
import QEC.Coding.CSS.Syndrome

/-!
# Joint Pauli recovery on the native CSS code

The reported binary syndrome splits into the two literal check families.
Both component budgets follow from the reduced Pauli weight and total
syndrome weight. Combining the two corrections gives the joint bound.
-/

namespace QLDPCEncoding

open QEC.Coding QEC.Coding.LocallyMinimalDistance QEC.Coding.PauliSymplectic

noncomputable section

section JointSyndrome

variable {I Z X : Type} [Fintype I] [Fintype Z] [Fintype X]

theorem hammingWeight_cssSyndrome_error (P : Bits I →ₗ[Bit] Bits Z) (Q : Bits I →ₗ[Bit] Bits X)
    (horth : ∀ p q, wordPairing (parityCheckRow P p) (parityCheckRow Q q) = 0)
    (e : Binary I) (reported : Bits (Z ⊕ X)) :
    HammingWeight (reported + stabilizerSyndrome (binaryCSSParityCheckGenerators P Q) e) =
      HammingWeight ((fun p => reported (.inl p)) + P e.vector.xPart) +
      HammingWeight ((fun q => reported (.inr q)) + Q e.vector.zPart) := by
  rw [binaryCSSSyndrome_eq_classicalSyndromes P Q horth]
  have hsplit : reported + Sum.elim (P e.vector.xPart) (Q e.vector.zPart) =
      Sum.elim ((fun p => reported (.inl p)) + P e.vector.xPart) ((fun q => reported (.inr q)) + Q e.vector.zPart) := by
    funext k
    cases k <;> rfl
  rw [hsplit, hammingWeight_sum_elim]

variable [DecidableEq I]

theorem joint_residual_of_component_bounds (P : Bits I →ₗ[Bit] Bits Z) (Q : Bits I →ₗ[Bit] Bits X)
    (horth : ∀ p q, wordPairing (parityCheckRow P p) (parityCheckRow Q q) = 0)
    (e : Binary I) (reported : Bits (Z ⊕ X)) (x z : Bits I) {K : ℝ}
    (hx : (cosetWeight HammingWeight (parityCheckRowCode Q).carrier.toAddSubgroup (e.vector.xPart + x) : ℝ) ≤
      K * HammingWeight ((fun p => reported (.inl p)) + P e.vector.xPart))
    (hz : (cosetWeight HammingWeight (parityCheckRowCode P).carrier.toAddSubgroup (e.vector.zPart + z) : ℝ) ≤
      K * HammingWeight ((fun q => reported (.inr q)) + Q e.vector.zPart)) :
    (cssReducedWeight (parityCheckRowCode Q).carrier (parityCheckRowCode P).carrier
      (binaryMul e (pauliOfComponents x z)) : ℝ) ≤
      K * HammingWeight (reported + stabilizerSyndrome (binaryCSSParityCheckGenerators P Q) e) := by
  let SX := (parityCheckRowCode Q).carrier
  let SZ := (parityCheckRowCode P).carrier
  have h : (cssReducedWeight SX SZ (binaryMul e (pauliOfComponents x z)) : ℝ) ≤
      (cosetWeight HammingWeight SX.toAddSubgroup (e.vector.xPart + x) : ℝ) +
        cosetWeight HammingWeight SZ.toAddSubgroup (e.vector.zPart + z) := by
    exact_mod_cast cssReducedWeight_le_sum SX SZ (binaryMul e (pauliOfComponents x z))
  rw [hammingWeight_cssSyndrome_error P Q horth, Nat.cast_add, mul_add]
  exact h.trans (add_le_add hx hz)

end JointSyndrome

def jointRecoveryRadius (ρ Δ lam : ℝ) : ℝ :=
  spectralMargin (ρ / 2) lam /
    (2 * quadraticCoefficient (ρ / 2) Δ * Δ ^ 2 * max (4 / (ρ * Δ) + 4 * Δ) (2 * Δ ^ 3))

theorem jointRecoveryRadius_pos {ρ Δ lam : ℝ} (hρ : 0 < ρ) (hΔ : 0 < Δ)
    (hγ : 0 < spectralMargin (ρ / 2) lam) : 0 < jointRecoveryRadius ρ Δ lam := by
  unfold jointRecoveryRadius quadraticCoefficient
  positivity

namespace Tanner

variable {A B C D E F G : Type} [Group G] [Fintype G] [DecidableEq G]
  [Fintype A] [Fintype B] [Fintype C] [Fintype D] [Fintype E] [Fintype F] [DecidableEq A] [DecidableEq B]
  (L : PairedLabels A G) (R : PairedLabels B G) (H : Matrix C A Bit) (J : Matrix D B Bit)
  (KA : Module.Basis E Bit (LinearMap.ker H.mulVecLin))
  (KB : Module.Basis F Bit (LinearMap.ker J.mulVecLin))

variable (xOrder : List (LocalMove (parityCheckRowCode H.mulVecLin) (parityCheckKernelCode J.mulVecLin)))
  (zOrder : List (LocalMove (parityCheckKernelCode H.mulVecLin) (parityCheckRowCode J.mulVecLin)))
  (xMoves : List (VertexMove (G := G) (parityCheckRowCode H.mulVecLin) (parityCheckKernelCode J.mulVecLin)))
  (zMoves : List (VertexMove (G := G) (parityCheckKernelCode H.mulVecLin) (parityCheckRowCode J.mulVecLin)))
  (reported : Bits ((Bool × Face E D G) ⊕ (Bool × Face C F G)))

def nativeWorklistPauliCorrection : Binary (Face A B G) :=
  pauliOfComponents (nativeXWorklistCorrection L R H J KA xOrder (fun p => reported (.inl p)))
    (nativeZWorklistCorrection L R H J KB zOrder (fun q => reported (.inr q)))

def nativeParallelPauliCorrection (ρ lam : ℝ) : Binary (Face A B G) :=
  pauliOfComponents (nativeXParallelCorrection L R H J KA xMoves (fun p => reported (.inl p)) ρ lam)
    (nativeZParallelCorrection L R H J KB zMoves (fun q => reported (.inr q)) ρ lam)

variable [DecidableEq C] [DecidableEq D] [Nonempty A] [Nonempty B]

/-- Both finite native decoders recover a joint Pauli error from one noisy
syndrome round within the common radius. -/
theorem native_jointRecovery (N : NativeNormalization L R H J)
    (hxOrder : ∀ m, m ∈ xOrder) (hzOrder : ∀ m, m ∈ zOrder)
    (hxMoves : ∀ m, m ∈ xMoves) (hzMoves : ∀ m, m ∈ zMoves) (e : Binary (Face A B G))
    {ρ lam : ℝ} (hΔ : Fintype.card B = Fintype.card A) (hρ : 0 < ρ) (hlam : 0 ≤ lam)
    (hL : WalkNormBound (leftSteps L) lam) (hR : WalkNormBound (rightSteps R) lam)
    (he : HasProductExpansion (parityCheckRowCode H.mulVecLin) (parityCheckKernelCode J.mulVecLin) (ρ * Fintype.card A))
    (heDual : HasProductExpansion (parityCheckKernelCode H.mulVecLin) (parityCheckRowCode J.mulVecLin) (ρ * Fintype.card A))
    (hγ : 0 < spectralMargin (ρ / 2) lam) :
    let P := nativeZChecks L R H J KA
    let Q := nativeXChecks L R H J KB
    let SX := (parityCheckRowCode Q).carrier
    let SZ := (parityCheckRowCode P).carrier
    let Δ : ℝ := Fintype.card A
    let a := ρ / 2
    let t := HammingWeight (reported + stabilizerSyndrome (binaryCSSParityCheckGenerators P Q) e)
    (cssReducedWeight SX SZ e : ℝ) + t ≤ jointRecoveryRadius ρ Δ lam * Fintype.card (Face A B G) →
      (cssReducedWeight SX SZ (binaryMul e (nativeWorklistPauliCorrection L R H J KA KB xOrder zOrder reported)) : ℝ) ≤
        Δ ^ 2 * (1 + 2 * (4 * a + 8) / spectralMargin a lam) * t ∧
      (cssReducedWeight SX SZ (binaryMul e (nativeParallelPauliCorrection L R H J KA KB xMoves zMoves reported ρ lam)) : ℝ) ≤
        Δ ^ 2 * (1 + 2 * ((4 * ρ + 8) * (parallelNoiseFactor a lam + 2)) / spectralMargin ρ lam) * t := by
  dsimp only
  intro hbudget
  let P := nativeZChecks L R H J KA
  let Q := nativeXChecks L R H J KB
  let SX := (parityCheckRowCode Q).carrier
  let SZ := (parityCheckRowCode P).carrier
  let Δ : ℝ := Fintype.card A
  let a := ρ / 2
  let Acoef := quadraticCoefficient a Δ
  let Lcoef := 4 / (ρ * Δ) + 4 * Δ
  let γ := spectralMargin a lam
  let w : ℝ := cssReducedWeight SX SZ e
  let t := HammingWeight (reported + stabilizerSyndrome (binaryCSSParityCheckGenerators P Q) e)
  let rP := fun p => reported (.inl p)
  let rQ := fun q => reported (.inr q)
  let wX := cosetWeight HammingWeight SX.toAddSubgroup e.vector.xPart
  let wZ := cosetWeight HammingWeight SZ.toAddSubgroup e.vector.zPart
  let tX := HammingWeight (rP + P e.vector.xPart)
  let tZ := HammingWeight (rQ + Q e.vector.zPart)
  have hpq := nativeChecks_orthogonal L R H J KA KB
  have hΔpos : 0 < Δ := by dsimp only [Δ]; exact_mod_cast Fintype.card_pos
  have ha : 0 < a := half_pos hρ
  have hA : 0 < Acoef := by dsimp only [Acoef, quadraticCoefficient]; positivity
  have hn : (Fintype.card (Face A B G) : ℝ) = Δ ^ 2 * Fintype.card G := by
    simp only [Face, Fintype.card_prod, hΔ, Nat.cast_mul, Δ, pow_two, mul_assoc]
  have ht : t = tX + tZ := hammingWeight_cssSyndrome_error P Q hpq e reported
  obtain ⟨hwX, hwZ⟩ := component_cosetWeights_le SX SZ e
  have hwX' : (wX : ℝ) ≤ w := by dsimp only [wX, w]; exact_mod_cast hwX
  have hwZ' : (wZ : ℝ) ≤ w := by dsimp only [wZ, w]; exact_mod_cast hwZ
  have htX : (tX : ℝ) ≤ t := by rw [ht, Nat.cast_add]; exact le_add_of_nonneg_right (by positivity)
  have htZ : (tZ : ℝ) ≤ t := by rw [ht, Nat.cast_add]; exact le_add_of_nonneg_left (by positivity)
  have hb : w + t ≤ (γ / (2 * Acoef * Δ ^ 2 * max Lcoef (2 * Δ ^ 3))) * (Δ ^ 2 * Fintype.card G) := by
    rw [← hn]
    exact hbudget
  have hX : Lcoef * wX + 2 * Δ ^ 3 * tX ≤ γ * Fintype.card G / (2 * Acoef) :=
    common_component_budget hΔpos (by positivity) (by positivity) hA ((add_le_add hwX' htX).trans hb)
  have hZ : Lcoef * wZ + 2 * Δ ^ 3 * tZ ≤ γ * Fintype.card G / (2 * Acoef) :=
    common_component_budget hΔpos (by positivity) (by positivity) hA ((add_le_add hwZ' htZ).trans hb)
  have hxs := nativeX_worklistRecovery L R H J KA KB N xOrder hxOrder rP e.vector.xPart hΔ hρ hlam hL hR he hγ hX
  have hzs := nativeZ_worklistRecovery L R H J KA KB N zOrder hzOrder rQ e.vector.zPart hΔ hρ hlam hL hR heDual hγ hZ
  have hxp := nativeX_parallelRecovery L R H J KA KB N xMoves hxMoves rP e.vector.xPart hΔ hρ hlam hL hR he hγ hX
  have hzp := nativeZ_parallelRecovery L R H J KA KB N zMoves hzMoves rQ e.vector.zPart hΔ hρ hlam hL hR heDual hγ hZ
  exact ⟨joint_residual_of_component_bounds P Q hpq e reported _ _ hxs hzs,
    joint_residual_of_component_bounds P Q hpq e reported _ _ hxp hzp⟩

end Tanner

end

end QLDPCEncoding
