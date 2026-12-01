import QLDPCEncoding.LocalMatrixCircuit
import QLDPCEncoding.SystematicEncoder
import QLDPCEncoding.SystematicShearCircuit

/-!
# The complete CNOT part of the encoder

Compile the left inverse transpose and the right forward change on the
physical faces. Each local label gate runs at every address in parallel.
The CNOT schedule implements the exact basis permutation of the encoder.
-/

namespace QLDPCEncoding

open QEC.Semantics

noncomputable section

theorem exists_parallelLocalCircuit {A K W : Type} [Fintype A] [DecidableEq A]
    [Fintype K] [DecidableEq K] [DecidableEq W]
    (place : K × A ≃ W) (M : (Matrix A A Bit)ˣ) (T : Module.End Bit (Bits W))
    (hT : ∀ (x : Bits W) k a, T x (place (k, a)) = M.val.mulVec (fun j => x (place (k, j))) a) :
    ∃ layers : List (List (CNOT W)), CNOT.ValidLayers layers ∧ CNOT.linearRun layers.flatten = T ∧
      layers.flatten.length ≤ Fintype.card K * (Fintype.card A * Fintype.card A) ∧
      layers.length ≤ Fintype.card A * Fintype.card A := by
  obtain ⟨gates, hcount, hrun⟩ := exists_localMatrixCircuit M.val ⟨M, rfl⟩
  let singles := gates.map fun gate => [gate]
  let layers := CNOT.parallelLayers (K := K) singles
  have hv : CNOT.ValidLayers singles := by
    intro l hl
    obtain ⟨gate, _, rfl⟩ := List.mem_map.mp hl
    simp
  have hflat (gs : List (CNOT A)) : (gs.map fun gate => [gate]).flatten = gs := by
    induction gs with
    | nil => rfl
    | cons gate rest ih =>
      simp only [List.map_cons, List.flatten_cons, List.singleton_append, ih]
  have hf : singles.flatten = gates := hflat gates
  refine ⟨CNOT.embedLayers place.toEmbedding layers,
    CNOT.embedLayers_valid _ (CNOT.parallelLayers_valid hv), ?_, ?_, ?_⟩
  · apply LinearMap.ext
    intro x
    rw [CNOT.linearRun_apply]
    funext w
    obtain ⟨⟨k, a⟩, rfl⟩ := place.surjective w
    have hplace := congrFun (CNOT.run_embedLayers_equiv place layers x) (k, a)
    have hrunFiber := congrFun (CNOT.run_parallelLayers singles (x ∘ place) k) a
    rw [hf, hrun] at hrunFiber
    exact hplace.trans (hrunFiber.trans (hT x k a).symm)
  · rw [CNOT.embedLayers_gateCount, CNOT.parallelLayers_gateCount, hf]
    exact Nat.mul_le_mul_left _ hcount
  · rwa [CNOT.embedLayers_depth, CNOT.parallelLayers_depth, show singles.length = gates.length by simp [singles]]

variable {A B C D G : Type} [Group G] [Fintype G] [DecidableEq G]
  [Fintype A] [Fintype B] [Fintype C] [Fintype D]
  [DecidableEq A] [DecidableEq B] [DecidableEq C] [DecidableEq D]
  {L : PairedLabels A G} {R : PairedLabels B G} {H : Matrix C A Bit} {J : Matrix D B Bit}
  (P : SystematicNativePivot L H) (Q : SystematicNativePivot R.reverseTranslations J)

/-- Four on-block stages implement the exact inverse normalizer, with the
two shear stages executed in two batches each. The bounds count the actual
inverse programs and allow the two local label counts to differ. -/
theorem exists_systematicEncodingCircuit (hG : IsPGroup 2 G) (jA jB : ℕ)
    (hA : inversePeriodBound G (Fintype.card C) (2 ^ jA))
    (hB : inversePeriodBound G (Fintype.card D) (2 ^ jB)) :
    ∃ layers : List (List (CNOT (Face A B G))), CNOT.ValidLayers layers ∧
      CNOT.linearRun layers.flatten = (systematicNormalizer P Q).symm.toLinearMap ∧
      layers.flatten.length ≤
        (Fintype.card B * (P.inverseProgram (2 ^ jA)).gateCount +
          (Fintype.card B * Fintype.card G) * (Fintype.card A * Fintype.card A)) +
        (Fintype.card A * (Q.inverseProgram (2 ^ jB)).gateCount +
          (Fintype.card A * Fintype.card G) * (Fintype.card B * Fintype.card B)) ∧
      layers.length ≤
        (2 * (P.inverseProgram (2 ^ jA)).length + Fintype.card A * Fintype.card A) +
        (2 * (Q.inverseProgram (2 ^ jB)).length + Fintype.card B * Fintype.card B) := by
  obtain ⟨sA, hvSA, hrSA, hgSA, hdSA⟩ := exists_leftShearCircuit P R hG jA hA
  obtain ⟨sB, hvSB, hrSB, hgSB, hdSB⟩ := exists_rightShearCircuit L Q hG jB hB
  let leftLocal : (B × G) × A ≃ Face A B G := Equiv.prodComm _ _
  let rightLocal : (A × G) × B ≃ Face A B G :=
    { toFun := fun p => (p.1.1, p.2, p.1.2)
      invFun := fun p => ((p.1, p.2.2), p.2.1)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  obtain ⟨cA, hvCA, hrCA, hgCA, hdCA⟩ :=
    exists_parallelLocalCircuit leftLocal P.localChange⁻¹
      (leftLine (atAddresses (P.localChange⁻¹).val.mulVecLin)) (fun _ _ _ => rfl)
  obtain ⟨cB, hvCB, hrCB, hgCB, hdCB⟩ :=
    exists_parallelLocalCircuit rightLocal Q.localChange
      (rightLine (atAddresses Q.localChange.val.mulVecLin)) (fun _ _ _ => rfl)
  have hst : CNOT.linearRun (CNOT.transposeLayers sA).flatten =
      leftLine (transpose (regularLine P.shearUnit.val)) := by
    rw [← CNOT.transpose_linearRun_layers, hrSA, transpose_leftLine]
  have hct : CNOT.linearRun (CNOT.transposeLayers cA).flatten =
      leftLine (transpose (atAddresses (P.localChange⁻¹).val.mulVecLin)) := by
    rw [← CNOT.transpose_linearRun_layers, hrCA, transpose_leftLine]
  let layers := CNOT.transposeLayers sA ++ (CNOT.transposeLayers cA ++ (sB ++ cB))
  refine ⟨layers, ?_, ?_, ?_, ?_⟩
  · intro layer hl
    dsimp only [layers] at hl
    simp only [List.mem_append] at hl
    rcases hl with hl | hl | hl | hl
    · exact CNOT.transposeLayers_valid hvSA layer hl
    · exact CNOT.transposeLayers_valid hvCA layer hl
    · exact hvSB layer hl
    · exact hvCB layer hl
  · simp only [layers, List.flatten_append, CNOT.linearRun_append, hst, hct, hrSB, hrCB]
    change _ = (rightLine Q.rightChange.toLinearMap).comp
      (leftLine (transpose P.leftChange.symm.toLinearMap))
    rw [Q.rightChange_factors, P.leftChange_inv_factors, transpose_comp, leftLine_comp, rightLine_comp]
    simp only [LinearMap.comp_assoc]
  · simp only [layers, List.flatten_append, List.length_append, CNOT.transposeLayers_gateCount, hgSA, hgSB]
    simp only [Fintype.card_prod] at hgCA hgCB
    omega
  · simp only [layers, List.length_append, CNOT.transposeLayers_depth, hdSA, hdSB]
    omega

local instance {ι : Type} [Finite ι] (S T : Set ι) : Fintype (FreeSites S T) := Fintype.ofFinite _

/-- An addressed schedule with the checked binary action realizes the
systematic encoder on arbitrary logical states. -/
theorem systematicEncode_eq_of_circuit (layers : List (List (CNOT (Face A B G))))
    (h : CNOT.linearRun layers.flatten = (systematicNormalizer P Q).symm.toLinearMap) :
    (coherent (CNOT.runPermutation layers.flatten)).toLinearIsometry.comp
        (prepareCoordinates (systematicXSites P Q) (systematicZSites P Q)) = systematicEncode P Q := by
  let N := systematicNormalizer P Q
  have hp : CNOT.runPermutation layers.flatten = N.symm.toEquiv := by
    apply Equiv.ext
    intro x
    change CNOT.run layers.flatten x = N.symm x
    rw [← CNOT.linearRun_apply, h]
    rfl
  have hu : coherent (CNOT.runPermutation layers.flatten) = (coherent N.toEquiv).symm := by
    rw [hp]
    apply (EuclideanSpace.basisFun (Bits (Face A B G)) ℂ).toBasis.ext_linearIsometryEquiv
    intro x
    change coherent N.symm.toEquiv (ket (Face A B G) x) = (coherent N.toEquiv).symm (ket (Face A B G) x)
    apply (coherent N.toEquiv).injective
    rw [LinearIsometryEquiv.apply_symm_apply, coherent_apply_ket, coherent_apply_ket]
    exact congrArg (ket (Face A B G)) (N.apply_symm_apply x)
  rw [hu]
  rfl

end

end QLDPCEncoding
