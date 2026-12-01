import QLDPCEncoding.CongruenceCompilerResources
import QLDPCEncoding.CongruenceNativeFamily

/-!
# Good congruence codes with a uniform check and encoder listing

Choose the local check matrices and the two pivot templates once. At each
level the computed output gives the native check rows and an exact
Hadamard and CNOT circuit for the same block.
-/

namespace QLDPCEncoding.CongruenceSeed.SLThreeAddress

open QEC.Coding QEC.Coding.PauliSymplectic QEC.Semantics CNOTProgram
open OrderedNativeShear (faceEquiv)
open NativeEncoderCompilation (MatchesNormalizer exists_fixedPivotData)
open OrderedNativeChecks (MatchesChecks)

noncomputable section

variable {k₀ k₁ m r e f : ℕ}

local instance {I : Type} [Finite I] (S T : Set I) : Fintype (FreeSites S T) := Fintype.ofFinite _

def HasCertifiedOutput (fixed : FixedFamilyData k₀ k₁ m r e f) (t : ℕ)
    (H J : Matrix (Fin r) (NativeLabel k₀ k₁ m) Bit)
    (KA : Module.Basis (Fin e) Bit (LinearMap.ker H.mulVecLin))
    (KB : Module.Basis (Fin f) Bit (LinearMap.ker J.mulVecLin)) : Prop :=
  let G := familyGroup fixed.seedMatrix t
  let _ : Fintype G := familyGroupFintype fixed.seedMatrix t
  let _ : DecidableEq G := Classical.decEq _
  let L := familyLabels fixed.seedMatrix t k₁ m
  let output := compile fixed t
  ∃ (P : SystematicNativePivot L H) (Q : SystematicNativePivot L.reverseTranslations J)
      (decode : fixed.address t ≃ G),
    MatchesChecks decode output.xChecks (parityCheckRow (nativeXChecks L L H J KB)) ∧
    MatchesChecks decode output.zChecks (parityCheckRow (nativeZChecks L L H J KA)) ∧
    MatchesNormalizer P Q decode output.gates

set_option maxHeartbeats 1000000 in
theorem HasCertifiedOutput.coherentRange (fixed : FixedFamilyData k₀ k₁ m r e f) (t : ℕ)
    (H J : Matrix (Fin r) (NativeLabel k₀ k₁ m) Bit)
    (KA : Module.Basis (Fin e) Bit (LinearMap.ker H.mulVecLin))
    (KB : Module.Basis (Fin f) Bit (LinearMap.ker J.mulVecLin))
    (h : HasCertifiedOutput fixed t H J KA KB) :
    let G := familyGroup fixed.seedMatrix t
    let _ : Fintype G := familyGroupFintype fixed.seedMatrix t
    let _ : DecidableEq G := Classical.decEq _
    let L := familyLabels fixed.seedMatrix t k₁ m
    let gates := (compile fixed t).gates
    ∃ (P : SystematicNativePivot L H) (Q : SystematicNativePivot L.reverseTranslations J)
        (decode : fixed.address t ≃ G),
      let cnot := CNOT.embedLayers (faceEquiv decode).toEmbedding gates.2
      let sites := {p | p ∈ gates.1.map (faceEquiv decode)}
      LinearMap.range ((coherent (CNOT.runPermutation cnot.flatten)).toLinearEquiv.toLinearMap.comp
        ((hadamardLayer sites).comp (zeroPadCoordinates (systematicXSites P Q) (systematicZSites P Q)))) =
          (binaryCSSStabilizerCodeOfParityChecks (nativeZChecks L L H J KA) (nativeXChecks L L H J KB)
            (nativeChecks_orthogonal L L H J KA KB)).code.carrier := by
  let G := familyGroup fixed.seedMatrix t
  let : Fintype G := familyGroupFintype fixed.seedMatrix t
  let : DecidableEq G := Classical.decEq _
  obtain ⟨P, Q, decode, _, _, hGate⟩ := h
  refine ⟨P, Q, decode, ?_⟩
  dsimp only
  have hsites : {p | p ∈ (compile fixed t).gates.1.map (faceEquiv decode)} = systematicXSites P Q :=
    Set.ext hGate.1
  let circuit := CNOT.embedLayers (faceEquiv decode).toEmbedding (compile fixed t).gates.2
  have henc := congrArg LinearIsometry.toLinearMap
    (systematicEncode_eq_of_circuit P Q circuit hGate.2.2.2)
  rw [hsites, ← prepareCoordinates_eq_hadamardLayer]
  change LinearMap.range (((coherent (CNOT.runPermutation circuit.flatten)).toLinearIsometry.comp
    (prepareCoordinates (systematicXSites P Q) (systematicZSites P Q))).toLinearMap) = _
  rw [henc]
  exact systematicEncode_range P Q KA KB

def HasCompiledNativeFamily (rate : ℝ) : Prop :=
  ∃ (k₀ k₁ m r e f : ℕ) (fixed : FixedFamilyData k₀ k₁ m r e f)
    (H J : Matrix (Fin r) (NativeLabel k₀ k₁ m) Bit)
    (KA : Module.Basis (Fin e) Bit (LinearMap.ker H.mulVecLin))
    (KB : Module.Basis (Fin f) Bit (LinearMap.ker J.mulVecLin)) (distance : ℝ),
    let A := NativeLabel k₀ k₁ m
    0 < distance ∧ fixed.left.localGates.length ≤ Fintype.card A * Fintype.card A ∧
      fixed.right.localGates.length ≤ Fintype.card A * Fintype.card A ∧
      HasLogarithmicCompilationResources fixed ∧
      ∀ t : ℕ,
        let G := familyGroup fixed.seedMatrix t
        let _ : Fintype G := familyGroupFintype fixed.seedMatrix t
        let _ : DecidableEq G := Classical.decEq _
        let L := familyLabels fixed.seedMatrix t k₁ m
        Fintype.card (Group (Fin 3) t) ≤ Fintype.card (Face A A G) ∧
          HasGoodLogarithmicNativeCode L L H J KA KB rate distance ∧
          HasCertifiedOutput fixed t H J KA KB

set_option maxHeartbeats 1500000 in
theorem exists_compiledNativeFamily (rate : ℝ) (hRate0 : 0 < rate) (hRate1 : rate < 1) :
    HasCompiledNativeFamily rate := by
  obtain ⟨seedNorm, hseed0, hseed1, hseed⟩ := slThree_uniform_walkNorm
  obtain ⟨k₀, P, k₁, m, r, H, J, rho, lam, _, hDim, hRate, hRho, hLam, hGap, _, hExp, hFam⟩ :=
    exists_uniform_nativeLocalFamily_of_seeds (Group (Fin 3)) slThreeLazyGenerator
      slThreeLazyInverseLabel slThreeLazyGenerator_inverse (isPGroup_fin_succ 2)
      hseed0 hseed1 hseed rate hRate0 hRate1
  let A := NativeLabel k₀ k₁ m
  let M : SeedMatrix k₀ := LinearMap.toMatrix' P
  have hM : Matrix.toLin' M = P := Matrix.toLin'_toMatrix' P
  rw [← hM] at hFam
  let G := familyGroup M
  let L := fun t => familyLabels M t k₁ m
  let : ∀ t, _root_.Group (G t) := fun _ => inferInstance
  let : ∀ t, Fintype (G t) := familyGroupFintype M
  have hG (t : ℕ) : IsPGroup 2 (G t) :=
    cayleyEdgeExtension_isPGroup _ _ (isPGroup_fin_succ 2 t)
  obtain ⟨_, _, _, _, hH, hJ, _, _⟩ := hFam 0
  have hH₀ : Function.Surjective (augmentedEndpointStack (L 0) H).mulVec := hH
  have hJ₀ : Function.Surjective (augmentedEndpointStack (L 0).reverseTranslations J).mulVec := hJ
  obtain ⟨left, hLGates, hL⟩ := exists_fixedPivotData L H hG (fun _ => rfl) hH₀ true
  obtain ⟨right, hRGates, hR⟩ :=
    exists_fixedPivotData (fun t => (L t).reverseTranslations) J hG (fun _ => rfl) hJ₀ false
  let KA := Module.finBasis Bit H.mulVecLin.ker
  let KB := Module.finBasis Bit J.mulVecLin.ker
  let fixed : FixedFamilyData k₀ k₁ m r _ _ :=
    ⟨_, (Fintype.equivFin _).symm, M, _, (Fintype.equivFin _).symm, left, right,
      fun u => (KA u).val, fun v => (KB v).val⟩
  let distance := relativeDistanceBound rho (Fintype.card A) lam
  have hGood (t : ℕ) :
      let _ : Fintype (G t) := familyGroupFintype M t
      let _ : DecidableEq (G t) := Classical.decEq _
      0 < distance ∧ Fintype.card (Group (Fin 3) t) ≤ Fintype.card (Face A A (G t)) ∧
        HasGoodLogarithmicNativeCode (L t) (L t) H J KA KB rate distance := by
    let : Fintype (G t) := familyGroupFintype M t
    let : DecidableEq (G t) := Classical.decEq _
    obtain ⟨hE, h2, hSize, hLog, hFt, hJt, hRight, hLeft⟩ := hFam t
    have hDim' : 2 * Fintype.card (Fin r) < Fintype.card A := by
      simpa only [Fintype.card_fin] using hDim
    have hRate' : rate ≤ (1 - 2 * (Fintype.card (Fin r) : ℝ) / Fintype.card A) ^ 2 := by
      simpa only [Fintype.card_fin] using hRate
    let E := cayleyEdgeKernel (seedGenerators t k₀) (Matrix.toLin' M)
    obtain ⟨hPos, good⟩ := good_logarithmic_nativeCode (L t) (L t) H J KA KB h2 E hE hLog hFt hJt
      hDim' hRate' hRho hLam hGap hLeft hRight hExp.1 hExp.2
    have hBlock : Fintype.card (G t) ≤ Fintype.card (Face A A (G t)) := by
      simp only [Fintype.card_prod, ← Nat.mul_assoc]
      have hA : 0 < Fintype.card A := (Nat.zero_le _).trans_lt hDim
      exact Nat.le_mul_of_pos_left _ (Nat.mul_pos hA hA)
    have hSize' : Fintype.card (Group (Fin 3) t) ≤ Nat.card (G t) := hSize
    exact ⟨hPos, hSize'.trans ((Nat.card_eq_fintype_card (α := G t)).le.trans hBlock), good⟩
  refine ⟨k₀, k₁, m, r, _, _, fixed, H, J, KA, KB, distance, (hGood 0).1, hLGates, hRGates,
    hasLogarithmicCompilationResources fixed, ?_⟩
  intro t
  refine ⟨(hGood t).2.1, (hGood t).2.2, ?_⟩
  obtain ⟨Pₜ, hPL, hNL, hgL⟩ := hL t
  obtain ⟨Qₜ, hPR, hNR, hgR⟩ := hR t
  exact ⟨Pₜ, Qₜ, compile_spec fixed t H J KA KB rfl rfl Pₜ Qₜ hPL hPR hNL hNR hgL hgR⟩

end

end QLDPCEncoding.CongruenceSeed.SLThreeAddress
