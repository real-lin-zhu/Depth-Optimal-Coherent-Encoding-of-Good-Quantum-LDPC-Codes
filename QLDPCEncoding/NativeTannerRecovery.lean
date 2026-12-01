import QLDPCEncoding.NativeCompatibility
import QLDPCEncoding.NativeTensorChecks
import QLDPCEncoding.TannerMeasuredRecovery

/-!
# Finite recovery for the literal native syndrome maps

The check index fixes the vertex used by the patch table. Endpoint
normalization supplies surjectivity of the reported syndrome maps.
-/

namespace QLDPCEncoding.Tanner

open QEC.Coding QEC.Coding.LocallyMinimalDistance QEC.Coding.QuantumTanner

noncomputable section

def nativeXCheckVertex {C F G : Type} (k : Bool × Face C F G) : Vertex G := (k.1, k.1, k.2.2.2)

def nativeZCheckVertex {E D G : Type} (k : Bool × Face E D G) : Vertex G := (!k.1, k.1, k.2.2.2)

variable {A B G : Type} [Group G] [Fintype A] [Fintype B] [Fintype G] [DecidableEq G]
  (L : PairedLabels A G) (R : PairedLabels B G)

private theorem check_localized_of_row {I : Type} [Fintype I]
    (P : Bits (Face A B G) →ₗ[Bit] Bits I) (k : I) (v : Vertex G) (w : Bits (A × B))
    (hrow : parityCheckRow P k = extendCorner L R v w) (u : Bits (Face A B G)) :
    P (extendCorner L R v (restrictCorner L R v u)) k = P u k := by
  have he (x : Bits (Face A B G)) : P x k = wordPairing (restrictCorner L R v x) w := by
    rw [← pairing_parityCheckRow P k x, hrow, wordPairing_apply, dotProduct_comm,
      ← wordPairing_apply, wordPairing_extendCorner]
  simp only [he, restrictCorner_extendCorner]

variable {C D E F : Type} [Fintype C] [Fintype D] [Fintype E] [Fintype F]
  (H : Matrix C A Bit) (J : Matrix D B Bit)
  (KA : Module.Basis E Bit (LinearMap.ker H.mulVecLin))
  (KB : Module.Basis F Bit (LinearMap.ker J.mulVecLin))

theorem nativeXCheck_localized (u : Bits (Face A B G)) (k : Bool × Face C F G) :
    nativeXChecks L R H J KB (extendCorner L R (nativeXCheckVertex k)
      (restrictCorner L R (nativeXCheckVertex k) u)) k = nativeXChecks L R H J KB u k := by
  rcases k with ⟨j, c, f, g⟩
  apply check_localized_of_row L R _ _ _ (tensorWord (H c) (KB f).val) _ u
  rw [nativeXChecks_row, extendCorner_tensorWord]
  rfl

theorem nativeZCheck_localized (u : Bits (Face A B G)) (k : Bool × Face E D G) :
    nativeZChecks L R H J KA (extendCorner L R (nativeZCheckVertex k)
      (restrictCorner L R (nativeZCheckVertex k) u)) k = nativeZChecks L R H J KA u k := by
  rcases k with ⟨j, e, d, g⟩
  apply check_localized_of_row L R _ _ _ (tensorWord (KA e).val (J d)) _ u
  rw [nativeZChecks_row, extendCorner_tensorWord]
  rfl

variable [DecidableEq A] [DecidableEq B]

def nativeXSequentialCorrection
    (allowed : List (VertexMove (G := G) (parityCheckRowCode H.mulVecLin) (parityCheckKernelCode J.mulVecLin)))
    (reported : Bits (Bool × Face E D G)) : Bits (Face A B G) :=
  measuredSequentialCorrection L R allowed true (nativeZChecks L R H J KA) nativeZCheckVertex reported

def nativeZSequentialCorrection
    (allowed : List (VertexMove (G := G) (parityCheckKernelCode H.mulVecLin) (parityCheckRowCode J.mulVecLin)))
    (reported : Bits (Bool × Face C F G)) : Bits (Face A B G) :=
  measuredSequentialCorrection L R allowed false (nativeXChecks L R H J KB) nativeXCheckVertex reported

def nativeXWorklistCorrection
    (order : List (LocalMove (parityCheckRowCode H.mulVecLin) (parityCheckKernelCode J.mulVecLin)))
    (reported : Bits (Bool × Face E D G)) : Bits (Face A B G) :=
  measuredWorklistCorrection L R order true (nativeZChecks L R H J KA) nativeZCheckVertex reported

def nativeZWorklistCorrection
    (order : List (LocalMove (parityCheckKernelCode H.mulVecLin) (parityCheckRowCode J.mulVecLin)))
    (reported : Bits (Bool × Face C F G)) : Bits (Face A B G) :=
  measuredWorklistCorrection L R order false (nativeXChecks L R H J KB) nativeXCheckVertex reported

def nativeXParallelCorrection
    (allowed : List (VertexMove (G := G) (parityCheckRowCode H.mulVecLin) (parityCheckKernelCode J.mulVecLin)))
    (reported : Bits (Bool × Face E D G)) (ρ lam : ℝ) : Bits (Face A B G) :=
  measuredParallelCorrection L R allowed true (nativeZChecks L R H J KA) nativeZCheckVertex reported ρ lam

def nativeZParallelCorrection
    (allowed : List (VertexMove (G := G) (parityCheckKernelCode H.mulVecLin) (parityCheckRowCode J.mulVecLin)))
    (reported : Bits (Bool × Face C F G)) (ρ lam : ℝ) : Bits (Face A B G) :=
  measuredParallelCorrection L R allowed false (nativeXChecks L R H J KB) nativeXCheckVertex reported ρ lam

private theorem nativeX_recovery_checks :
    let P := nativeZChecks L R H J KA
    let S := (parityCheckRowCode (nativeXChecks L R H J KB)).carrier
    let CA := parityCheckRowCode H.mulVecLin
    let CB := parityCheckKernelCode J.mulVecLin
    S ≤ LinearMap.ker P ∧
      (∀ u v, vertexColor v = true → (∀ k, nativeZCheckVertex k = v → P u k = 0) →
        restrictCorner L R v u ∈ (dualTensorCode CA CB).carrier) ∧
      (∀ v, vertexColor v ≠ true → ∀ z ∈ (tensorCode CA CB).carrier, extendCorner L R v z ∈ S) := by
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · change (parityCheckRowCode (nativeXChecks L R H J KB)).carrier ≤ (parityCheckKernelCode (nativeZChecks L R H J KA)).carrier
    rw [← parityCheckRowCode_dual_eq_kernelCode]
    apply (parityCheckRows_orthogonal_iff_rowCode_le_dual _ _).mp
    intro q p
    rw [wordPairing_apply, dotProduct_comm, ← wordPairing_apply]
    exact nativeChecks_orthogonal L R H J KA KB p q
  · intro u v hv hz
    rcases v with ⟨i, j, g⟩
    have hij : i = !j := by cases i <;> cases j <;> simp_all [vertexColor]
    subst i
    exact restrictCorner_of_nativeZ_zero L R H J KA (!j, j, g) hv u (fun c d => hz (j, c, d, g) rfl)
  · intro v hv z hz
    exact extendCorner_mem_nativeXRows L R H J KB v (Bool.eq_false_of_not_eq_true hv) hz

private theorem nativeZ_recovery_checks :
    let P := nativeXChecks L R H J KB
    let S := (parityCheckRowCode (nativeZChecks L R H J KA)).carrier
    let CA := parityCheckKernelCode H.mulVecLin
    let CB := parityCheckRowCode J.mulVecLin
    S ≤ LinearMap.ker P ∧
      (∀ u v, vertexColor v = false → (∀ k, nativeXCheckVertex k = v → P u k = 0) →
        restrictCorner L R v u ∈ (dualTensorCode CA CB).carrier) ∧
      (∀ v, vertexColor v ≠ false → ∀ z ∈ (tensorCode CA CB).carrier, extendCorner L R v z ∈ S) := by
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · change (parityCheckRowCode (nativeZChecks L R H J KA)).carrier ≤ (parityCheckKernelCode (nativeXChecks L R H J KB)).carrier
    rw [← parityCheckRowCode_dual_eq_kernelCode]
    exact (parityCheckRows_orthogonal_iff_rowCode_le_dual _ _).mp (nativeChecks_orthogonal L R H J KA KB)
  · intro u v hv hz
    rcases v with ⟨i, j, g⟩
    have hij : i = j := by cases i <;> cases j <;> simp_all [vertexColor]
    subst i
    exact restrictCorner_of_nativeX_zero L R H J KB (j, j, g) hv u (fun c f => hz (j, c, f, g) rfl)
  · intro v hv z hz
    exact extendCorner_mem_nativeZRows L R H J KA v (Bool.eq_true_of_not_eq_false hv) hz

variable [DecidableEq C] [DecidableEq D] [Nonempty A] [Nonempty B]

theorem nativeX_sequentialRecovery (N : NativeNormalization L R H J)
    (allowed : List (VertexMove (G := G) (parityCheckRowCode H.mulVecLin) (parityCheckKernelCode J.mulVecLin)))
    (hwhole : ∀ m, m ∈ allowed) (reported : Bits (Bool × Face E D G)) (e : Bits (Face A B G))
    {ρ lam : ℝ} (hΔ : Fintype.card B = Fintype.card A) (hρ : 0 < ρ) (hlam : 0 ≤ lam)
    (hL : WalkNormBound (leftSteps L) lam) (hR : WalkNormBound (rightSteps R) lam)
    (he : HasProductExpansion (parityCheckRowCode H.mulVecLin) (parityCheckKernelCode J.mulVecLin) (ρ * Fintype.card A))
    (hγ : 0 < spectralMargin (ρ / 2) lam) :
    let Δ : ℝ := Fintype.card A
    let a := ρ / 2
    let t := HammingWeight (reported + nativeZChecks L R H J KA e)
    let S := (parityCheckRowCode (nativeXChecks L R H J KB)).carrier.toAddSubgroup
    let w := cosetWeight HammingWeight S e
    (4 / (ρ * Δ) + 4 * Δ) * w + 2 * Δ ^ 3 * t ≤ spectralMargin a lam * Fintype.card G / (2 * quadraticCoefficient a Δ) →
    (cosetWeight HammingWeight S (e + nativeXSequentialCorrection L R H J KA allowed reported) : ℝ) ≤
      Δ ^ 2 * (1 + 2 * (4 * a + 8) / spectralMargin a lam) * t := by
  obtain ⟨hzero, hlocal, hstab⟩ := nativeX_recovery_checks L R H J KA KB
  exact measuredSequentialCorrection_residual L R allowed hwhole true (nativeZChecks L R H J KA) nativeZCheckVertex reported e
    hΔ hρ hlam hL hR he hγ (N.nativeZChecks_surjective KA) hzero (nativeZCheck_localized L R H J KA) hlocal hstab

theorem nativeZ_sequentialRecovery (N : NativeNormalization L R H J)
    (allowed : List (VertexMove (G := G) (parityCheckKernelCode H.mulVecLin) (parityCheckRowCode J.mulVecLin)))
    (hwhole : ∀ m, m ∈ allowed) (reported : Bits (Bool × Face C F G)) (e : Bits (Face A B G))
    {ρ lam : ℝ} (hΔ : Fintype.card B = Fintype.card A) (hρ : 0 < ρ) (hlam : 0 ≤ lam)
    (hL : WalkNormBound (leftSteps L) lam) (hR : WalkNormBound (rightSteps R) lam)
    (he : HasProductExpansion (parityCheckKernelCode H.mulVecLin) (parityCheckRowCode J.mulVecLin) (ρ * Fintype.card A))
    (hγ : 0 < spectralMargin (ρ / 2) lam) :
    let Δ : ℝ := Fintype.card A
    let a := ρ / 2
    let t := HammingWeight (reported + nativeXChecks L R H J KB e)
    let S := (parityCheckRowCode (nativeZChecks L R H J KA)).carrier.toAddSubgroup
    let w := cosetWeight HammingWeight S e
    (4 / (ρ * Δ) + 4 * Δ) * w + 2 * Δ ^ 3 * t ≤ spectralMargin a lam * Fintype.card G / (2 * quadraticCoefficient a Δ) →
    (cosetWeight HammingWeight S (e + nativeZSequentialCorrection L R H J KB allowed reported) : ℝ) ≤
      Δ ^ 2 * (1 + 2 * (4 * a + 8) / spectralMargin a lam) * t := by
  obtain ⟨hzero, hlocal, hstab⟩ := nativeZ_recovery_checks L R H J KA KB
  exact measuredSequentialCorrection_residual L R allowed hwhole false (nativeXChecks L R H J KB) nativeXCheckVertex reported e
    hΔ hρ hlam hL hR he hγ (N.nativeXChecks_surjective KB) hzero (nativeXCheck_localized L R H J KB) hlocal hstab

theorem nativeX_worklistRecovery (N : NativeNormalization L R H J)
    (order : List (LocalMove (parityCheckRowCode H.mulVecLin) (parityCheckKernelCode J.mulVecLin)))
    (hwhole : ∀ m, m ∈ order) (reported : Bits (Bool × Face E D G)) (e : Bits (Face A B G))
    {ρ lam : ℝ} (hΔ : Fintype.card B = Fintype.card A) (hρ : 0 < ρ) (hlam : 0 ≤ lam)
    (hL : WalkNormBound (leftSteps L) lam) (hR : WalkNormBound (rightSteps R) lam)
    (he : HasProductExpansion (parityCheckRowCode H.mulVecLin) (parityCheckKernelCode J.mulVecLin) (ρ * Fintype.card A))
    (hγ : 0 < spectralMargin (ρ / 2) lam) :
    let Δ : ℝ := Fintype.card A
    let a := ρ / 2
    let t := HammingWeight (reported + nativeZChecks L R H J KA e)
    let S := (parityCheckRowCode (nativeXChecks L R H J KB)).carrier.toAddSubgroup
    let w := cosetWeight HammingWeight S e
    (4 / (ρ * Δ) + 4 * Δ) * w + 2 * Δ ^ 3 * t ≤ spectralMargin a lam * Fintype.card G / (2 * quadraticCoefficient a Δ) →
    (cosetWeight HammingWeight S (e + nativeXWorklistCorrection L R H J KA order reported) : ℝ) ≤
      Δ ^ 2 * (1 + 2 * (4 * a + 8) / spectralMargin a lam) * t := by
  obtain ⟨hzero, hlocal, hstab⟩ := nativeX_recovery_checks L R H J KA KB
  exact measuredWorklistCorrection_residual L R order hwhole true (nativeZChecks L R H J KA) nativeZCheckVertex reported e
    hΔ hρ hlam hL hR he hγ (N.nativeZChecks_surjective KA) hzero (nativeZCheck_localized L R H J KA) hlocal hstab

theorem nativeZ_worklistRecovery (N : NativeNormalization L R H J)
    (order : List (LocalMove (parityCheckKernelCode H.mulVecLin) (parityCheckRowCode J.mulVecLin)))
    (hwhole : ∀ m, m ∈ order) (reported : Bits (Bool × Face C F G)) (e : Bits (Face A B G))
    {ρ lam : ℝ} (hΔ : Fintype.card B = Fintype.card A) (hρ : 0 < ρ) (hlam : 0 ≤ lam)
    (hL : WalkNormBound (leftSteps L) lam) (hR : WalkNormBound (rightSteps R) lam)
    (he : HasProductExpansion (parityCheckKernelCode H.mulVecLin) (parityCheckRowCode J.mulVecLin) (ρ * Fintype.card A))
    (hγ : 0 < spectralMargin (ρ / 2) lam) :
    let Δ : ℝ := Fintype.card A
    let a := ρ / 2
    let t := HammingWeight (reported + nativeXChecks L R H J KB e)
    let S := (parityCheckRowCode (nativeZChecks L R H J KA)).carrier.toAddSubgroup
    let w := cosetWeight HammingWeight S e
    (4 / (ρ * Δ) + 4 * Δ) * w + 2 * Δ ^ 3 * t ≤ spectralMargin a lam * Fintype.card G / (2 * quadraticCoefficient a Δ) →
    (cosetWeight HammingWeight S (e + nativeZWorklistCorrection L R H J KB order reported) : ℝ) ≤
      Δ ^ 2 * (1 + 2 * (4 * a + 8) / spectralMargin a lam) * t := by
  obtain ⟨hzero, hlocal, hstab⟩ := nativeZ_recovery_checks L R H J KA KB
  exact measuredWorklistCorrection_residual L R order hwhole false (nativeXChecks L R H J KB) nativeXCheckVertex reported e
    hΔ hρ hlam hL hR he hγ (N.nativeXChecks_surjective KB) hzero (nativeXCheck_localized L R H J KB) hlocal hstab

theorem nativeX_parallelRecovery (N : NativeNormalization L R H J)
    (allowed : List (VertexMove (G := G) (parityCheckRowCode H.mulVecLin) (parityCheckKernelCode J.mulVecLin)))
    (hwhole : ∀ m, m ∈ allowed) (reported : Bits (Bool × Face E D G)) (e : Bits (Face A B G))
    {ρ lam : ℝ} (hΔ : Fintype.card B = Fintype.card A) (hρ : 0 < ρ) (hlam : 0 ≤ lam)
    (hL : WalkNormBound (leftSteps L) lam) (hR : WalkNormBound (rightSteps R) lam)
    (he : HasProductExpansion (parityCheckRowCode H.mulVecLin) (parityCheckKernelCode J.mulVecLin) (ρ * Fintype.card A))
    (hγ : 0 < spectralMargin (ρ / 2) lam) :
    let Δ : ℝ := Fintype.card A
    let a := ρ / 2
    let t := HammingWeight (reported + nativeZChecks L R H J KA e)
    let S := (parityCheckRowCode (nativeXChecks L R H J KB)).carrier.toAddSubgroup
    let w := cosetWeight HammingWeight S e
    (4 / (ρ * Δ) + 4 * Δ) * w + 2 * Δ ^ 3 * t ≤ spectralMargin a lam * Fintype.card G / (2 * quadraticCoefficient a Δ) →
    (cosetWeight HammingWeight S (e + nativeXParallelCorrection L R H J KA allowed reported ρ lam) : ℝ) ≤
      Δ ^ 2 * (1 + 2 * ((4 * ρ + 8) * (parallelNoiseFactor a lam + 2)) / spectralMargin ρ lam) * t := by
  obtain ⟨hzero, hlocal, hstab⟩ := nativeX_recovery_checks L R H J KA KB
  exact measuredParallelCorrection_residual L R allowed hwhole true (nativeZChecks L R H J KA) nativeZCheckVertex reported e
    hΔ hρ hlam hL hR he hγ (N.nativeZChecks_surjective KA) hzero (nativeZCheck_localized L R H J KA) hlocal hstab

theorem nativeZ_parallelRecovery (N : NativeNormalization L R H J)
    (allowed : List (VertexMove (G := G) (parityCheckKernelCode H.mulVecLin) (parityCheckRowCode J.mulVecLin)))
    (hwhole : ∀ m, m ∈ allowed) (reported : Bits (Bool × Face C F G)) (e : Bits (Face A B G))
    {ρ lam : ℝ} (hΔ : Fintype.card B = Fintype.card A) (hρ : 0 < ρ) (hlam : 0 ≤ lam)
    (hL : WalkNormBound (leftSteps L) lam) (hR : WalkNormBound (rightSteps R) lam)
    (he : HasProductExpansion (parityCheckKernelCode H.mulVecLin) (parityCheckRowCode J.mulVecLin) (ρ * Fintype.card A))
    (hγ : 0 < spectralMargin (ρ / 2) lam) :
    let Δ : ℝ := Fintype.card A
    let a := ρ / 2
    let t := HammingWeight (reported + nativeXChecks L R H J KB e)
    let S := (parityCheckRowCode (nativeZChecks L R H J KA)).carrier.toAddSubgroup
    let w := cosetWeight HammingWeight S e
    (4 / (ρ * Δ) + 4 * Δ) * w + 2 * Δ ^ 3 * t ≤ spectralMargin a lam * Fintype.card G / (2 * quadraticCoefficient a Δ) →
    (cosetWeight HammingWeight S (e + nativeZParallelCorrection L R H J KB allowed reported ρ lam) : ℝ) ≤
      Δ ^ 2 * (1 + 2 * ((4 * ρ + 8) * (parallelNoiseFactor a lam + 2)) / spectralMargin ρ lam) * t := by
  obtain ⟨hzero, hlocal, hstab⟩ := nativeZ_recovery_checks L R H J KA KB
  exact measuredParallelCorrection_residual L R allowed hwhole false (nativeXChecks L R H J KB) nativeXCheckVertex reported e
    hΔ hρ hlam hL hR he hγ (N.nativeXChecks_surjective KB) hzero (nativeXCheck_localized L R H J KB) hlocal hstab

end

end QLDPCEncoding.Tanner
