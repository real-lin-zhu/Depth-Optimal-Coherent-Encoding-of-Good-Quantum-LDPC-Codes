import QLDPCEncoding.OrderedNativeShear
import QLDPCEncoding.SystematicEncodingCircuit
import QLDPCEncoding.HadamardInitialization

/-!
# The ordered CNOT layers and Hadamard sites of the native encoder

Local CNOTs are copied at every address in a fixed order. The physical
encoder then consists of a transposed left shear, a transposed left local
change, a right shear, and a right local change. Its Hadamard list is the
literal X rectangle in the systematic coordinates.
-/

namespace QLDPCEncoding.OrderedNativeEncoder

open QEC.Semantics CNOTProgram
open OrderedNativeShear (faceEquiv)

variable {A B C D G X K K' : Type}
  {a b n nA nB k k' : ℕ}

def emitLocal {F U V : Type} {m : ℕ} (order : Fin m ≃ F)
    (place : F × U ↪ V) (gates : List (CNOT U)) : List (List (CNOT V)) :=
  CNOT.embedLayers place (OrderedLineCircuit.parallelLayers order (gates.map fun g => [g]))

private theorem flatten_singletons {U : Type} (gates : List (CNOT U)) :
    (gates.map fun g => [g]).flatten = gates := by
  induction gates with
  | nil => rfl
  | cons g gs ih => simp [ih]

private theorem emitLocal_depth {F U V : Type} {m : ℕ} (order : Fin m ≃ F)
    (place : F × U ↪ V) (gates : List (CNOT U)) :
    (emitLocal order place gates).length = gates.length := by
  rw [emitLocal, CNOT.embedLayers_depth, OrderedLineCircuit.parallel_depth, List.length_map]

private theorem emitLocal_gateCount {F U V : Type} {m : ℕ} (order : Fin m ≃ F)
    (place : F × U ↪ V) (gates : List (CNOT U)) :
    (emitLocal order place gates).flatten.length = m * gates.length := by
  rw [emitLocal, CNOT.embedLayers_gateCount, OrderedLineCircuit.parallel_gateCount, flatten_singletons]

private theorem emitLocal_valid {F U V : Type} {m : ℕ} (order : Fin m ≃ F)
    (place : F × U ↪ V) (gates : List (CNOT U)) :
    CNOT.ValidLayers (emitLocal order place gates) := by
  apply CNOT.embedLayers_valid
  apply OrderedLineCircuit.parallel_valid
  intro layer hl
  obtain ⟨g, _, rfl⟩ := List.mem_map.mp hl
  simp

private theorem emitLocal_run_decoded {F U V V' : Type} {m : ℕ}
    [DecidableEq F] [DecidableEq U] [DecidableEq V] [DecidableEq V'] [Fintype U]
    (order : Fin m ≃ F) (place : F × U ≃ V) (decode : V ≃ V')
    (gates : List (CNOT U)) (M : Matrix U U Bit)
    (hM : ∀ x, CNOT.run gates x = M.mulVec x)
    (T : Module.End Bit (Bits V'))
    (hT : ∀ x f u, T x (decode (place (f, u))) =
      M.mulVec (fun v => x (decode (place (f, v)))) u) :
    CNOT.linearRun (CNOT.embedLayers decode.toEmbedding
      (emitLocal order place.toEmbedding gates)).flatten = T := by
  let singles := gates.map fun g => [g]
  let lifted := OrderedLineCircuit.parallelLayers order singles
  apply LinearMap.ext
  intro x
  rw [CNOT.linearRun_apply]
  funext w
  obtain ⟨⟨f, u⟩, rfl⟩ := (place.trans decode).surjective w
  have hd := congrFun (CNOT.run_embedLayers_equiv decode
    (emitLocal order place.toEmbedding gates) x) (place (f, u))
  have hp := congrFun (CNOT.run_embedLayers_equiv place lifted (x ∘ decode)) (f, u)
  have hr := congrFun (OrderedLineCircuit.run_parallel order singles ((x ∘ decode) ∘ place) f) u
  rw [show singles.flatten = gates from flatten_singletons gates, hM] at hr
  exact hd.trans (hp.trans (hr.trans (hT x f u).symm))

def rightLocalPlace (Y : Type) : (A × Y) × B ≃ Face A B Y where
  toFun p := (p.1.1, p.2, p.1.2)
  invFun p := ((p.1, p.2.2), p.2.1)
  left_inv _ := rfl
  right_inv _ := rfl

private theorem decode_append {U V : Type} (d : U ↪ V) (l r : List (List (CNOT U))) :
    CNOT.embedLayers d (l ++ r) = CNOT.embedLayers d l ++ CNOT.embedLayers d r := List.map_append

private theorem decode_transpose {U V : Type} (d : U ↪ V) (layers : List (List (CNOT U))) :
    CNOT.embedLayers d (CNOT.transposeLayers layers) =
      CNOT.transposeLayers (CNOT.embedLayers d layers) := by
  simp only [CNOT.embedLayers, CNOT.transposeLayers, List.map_map, List.map_reverse, Function.comp_def]
  rfl

section Layout

variable [Fintype A] [Fintype B] [Fintype C] [Fintype D] [DecidableEq A] [DecidableEq B]
  (left : NativePivotLayout A C) (right : NativePivotLayout B D)

def emitHadamardsFromLayout (leftOrder : Fin a ≃ A) (rightOrder : Fin b ≃ B)
    (addressOrder : Fin n ≃ X) : List (Face A B X) :=
  (OrderedTranslationTerms.enumerate leftOrder ×ˢ
    (OrderedTranslationTerms.enumerate rightOrder ×ˢ OrderedTranslationTerms.enumerate addressOrder)).filter
      fun p => decide
        ((p.1 ∈ left.pivotLabels false ∧ p.2.1 ∉ right.pivotLabels false) ∨
          (p.1 ∈ left.pivotLabels true ∧ p.2.1 ∉ right.pivotLabels true))

omit [Fintype A] [Fintype B] in
theorem emitHadamardsFromLayout_length_le (leftOrder : Fin a ≃ A) (rightOrder : Fin b ≃ B)
    (addressOrder : Fin n ≃ X) :
    (emitHadamardsFromLayout left right leftOrder rightOrder addressOrder).length ≤ a * b * n := by
  unfold emitHadamardsFromLayout
  refine (List.length_filter_le _ _).trans ?_
  simp [OrderedTranslationTerms.enumerate, List.length_product, Nat.mul_assoc]

variable (leftFibers : Fin nA ≃ B × X) (rightFibers : Fin nB ≃ A × X)
    (rowOrder : Fin k ≃ K) (rowPair : K × Bool ≃ B)
    (colOrder : Fin k' ≃ K') (colPair : K' × Bool ≃ A)
    (leftInverse : List (List (CNOT (Wires (↥left.inputLabels × X) (C × X)))))
    (rightInverse : List (List (CNOT (Wires (↥right.inputLabels × X) (D × X)))))
    (leftLocal : List (CNOT A)) (rightLocal : List (CNOT B))

def emitCNOTsFromLayout : List (List (CNOT (Face A B X))) :=
  CNOT.transposeLayers (OrderedNativeShear.Layout.emitLeft left rowOrder rowPair leftInverse) ++
    (CNOT.transposeLayers (emitLocal leftFibers (Equiv.prodComm (B × X) A).toEmbedding leftLocal) ++
      (OrderedNativeShear.Layout.emitRight right colOrder colPair rightInverse ++
        emitLocal rightFibers (rightLocalPlace X).toEmbedding rightLocal))

theorem emitCNOTsFromLayout_depth :
    (emitCNOTsFromLayout left right leftFibers rightFibers rowOrder rowPair colOrder colPair
      leftInverse rightInverse leftLocal rightLocal).length =
      2 * leftInverse.length + leftLocal.length + 2 * rightInverse.length + rightLocal.length := by
  simp only [emitCNOTsFromLayout, List.length_append, CNOT.transposeLayers_depth, emitLocal_depth,
    OrderedNativeShear.Layout.left_depth, OrderedNativeShear.Layout.right_depth, Nat.add_assoc]

theorem emitCNOTsFromLayout_gateCount :
    (emitCNOTsFromLayout left right leftFibers rightFibers rowOrder rowPair colOrder colPair
      leftInverse rightInverse leftLocal rightLocal).flatten.length =
      2 * k * leftInverse.flatten.length + nA * leftLocal.length +
        2 * k' * rightInverse.flatten.length + nB * rightLocal.length := by
  simp only [emitCNOTsFromLayout, List.flatten_append, List.length_append, CNOT.transposeLayers_gateCount,
    emitLocal_gateCount, OrderedNativeShear.Layout.left_gateCount, OrderedNativeShear.Layout.right_gateCount,
    Nat.add_assoc]

end Layout

variable [Group G] [Fintype A] [Fintype B] [Fintype C] [Fintype D]
  [DecidableEq A] [DecidableEq B] [DecidableEq C] [DecidableEq D]
  {L : PairedLabels A G} {R : PairedLabels B G} {H : Matrix C A Bit} {J : Matrix D B Bit}
  (P : SystematicNativePivot L H) (Q : SystematicNativePivot R.reverseTranslations J)

abbrev emitHadamards (leftOrder : Fin a ≃ A) (rightOrder : Fin b ≃ B)
    (addressOrder : Fin n ≃ X) : List (Face A B X) :=
  emitHadamardsFromLayout P.layout Q.layout leftOrder rightOrder addressOrder

theorem emitHadamards_nodup (leftOrder : Fin a ≃ A) (rightOrder : Fin b ≃ B) (addressOrder : Fin n ≃ X) :
    (emitHadamards P Q leftOrder rightOrder addressOrder).Nodup :=
  ((OrderedTranslationTerms.enumerate_nodup leftOrder).product
    ((OrderedTranslationTerms.enumerate_nodup rightOrder).product
      (OrderedTranslationTerms.enumerate_nodup addressOrder))).filter _

theorem emitHadamards_length_le (leftOrder : Fin a ≃ A) (rightOrder : Fin b ≃ B)
    (addressOrder : Fin n ≃ X) :
    (emitHadamards P Q leftOrder rightOrder addressOrder).length ≤ a * b * n :=
  emitHadamardsFromLayout_length_le P.layout Q.layout leftOrder rightOrder addressOrder

theorem mem_decoded_hadamards (decode : X ≃ G)
    (leftOrder : Fin a ≃ A) (rightOrder : Fin b ≃ B) (addressOrder : Fin n ≃ X) (p : Face A B G) :
    p ∈ (emitHadamards P Q leftOrder rightOrder addressOrder).map (faceEquiv decode) ↔
      p ∈ systematicXSites P Q := by
  have hs (q : Face A B X) : q ∈ emitHadamards P Q leftOrder rightOrder addressOrder ↔
      faceEquiv decode q ∈ systematicXSites P Q := by
    rcases q with ⟨i, j, x⟩
    simp only [emitHadamards, emitHadamardsFromLayout, List.mem_filter, List.mem_product,
      OrderedTranslationTerms.mem_enumerate, true_and, decide_eq_true_eq, xSites, Set.mem_ofPred_eq]
    rfl
  rw [List.mem_map]
  constructor
  · rintro ⟨q, hq, rfl⟩
    exact (hs q).mp hq
  · intro hp
    let q := (faceEquiv decode).symm p
    have he : faceEquiv decode q = p := Equiv.apply_symm_apply _ _
    exact ⟨q, (hs q).mpr (he.symm ▸ hp), he⟩

variable (leftFibers : Fin nA ≃ B × X) (rightFibers : Fin nB ≃ A × X)
    (rowOrder : Fin k ≃ K) (rowPair : K × Bool ≃ B)
    (colOrder : Fin k' ≃ K') (colPair : K' × Bool ≃ A)
    (leftInverse : List (List (CNOT (Wires (↥P.inputLabels × X) (C × X)))))
    (rightInverse : List (List (CNOT (Wires (↥Q.inputLabels × X) (D × X)))))
    (leftLocal : List (CNOT A)) (rightLocal : List (CNOT B))

abbrev emitCNOTs : List (List (CNOT (Face A B X))) :=
  emitCNOTsFromLayout P.layout Q.layout leftFibers rightFibers rowOrder rowPair colOrder colPair
    leftInverse rightInverse leftLocal rightLocal

theorem emitCNOTs_depth :
    (emitCNOTs P Q leftFibers rightFibers rowOrder rowPair colOrder colPair
      leftInverse rightInverse leftLocal rightLocal).length =
      2 * leftInverse.length + leftLocal.length + 2 * rightInverse.length + rightLocal.length :=
  emitCNOTsFromLayout_depth P.layout Q.layout leftFibers rightFibers rowOrder rowPair colOrder colPair
    leftInverse rightInverse leftLocal rightLocal

theorem emitCNOTs_gateCount :
    (emitCNOTs P Q leftFibers rightFibers rowOrder rowPair colOrder colPair
      leftInverse rightInverse leftLocal rightLocal).flatten.length =
      2 * k * leftInverse.flatten.length + nA * leftLocal.length +
        2 * k' * rightInverse.flatten.length + nB * rightLocal.length :=
  emitCNOTsFromLayout_gateCount P.layout Q.layout leftFibers rightFibers rowOrder rowPair colOrder colPair
    leftInverse rightInverse leftLocal rightLocal

theorem emitCNOTs_valid (hl : CNOT.ValidLayers leftInverse) (hr : CNOT.ValidLayers rightInverse) :
    CNOT.ValidLayers (emitCNOTs P Q leftFibers rightFibers rowOrder rowPair colOrder colPair
      leftInverse rightInverse leftLocal rightLocal) := by
  intro layer hlayer
  simp only [emitCNOTs, emitCNOTsFromLayout, List.mem_append] at hlayer
  rcases hlayer with hm | hm | hm | hm
  · exact CNOT.transposeLayers_valid (CNOT.embedLayers_valid _
      (OrderedLineCircuit.emitLines_valid rowOrder rowPair _ hl)) layer hm
  · exact CNOT.transposeLayers_valid (emitLocal_valid leftFibers _ _) layer hm
  · exact CNOT.embedLayers_valid _ (OrderedLineCircuit.emitLines_valid colOrder colPair _ hr) layer hm
  · exact emitLocal_valid rightFibers _ _ layer hm

variable [Fintype K] [Fintype K'] [Fintype G]
  [DecidableEq K] [DecidableEq K'] [DecidableEq G] [DecidableEq X]

/-- The four emitted CNOT stages implement the exact encoder permutation. -/
theorem run_emitCNOTs (decode : X ≃ G) (hG : IsPGroup 2 G) (jA jB : ℕ)
    (htA : inversePeriodBound G (Fintype.card C) (2 ^ jA))
    (htB : inversePeriodBound G (Fintype.card D) (2 ^ jB))
    (hsA : ∀ x, CNOT.run (CNOT.embedLayers (OrderedInverseCircuit.wireEquiv decode).toEmbedding
      leftInverse).flatten x = wirePermutation (P.inverseProgram (2 ^ jA)) x)
    (hsB : ∀ x, CNOT.run (CNOT.embedLayers (OrderedInverseCircuit.wireEquiv decode).toEmbedding
      rightInverse).flatten x =
        wirePermutation (rightTranslationInverseAdder Q.pivot Q.loadBlock (2 ^ jB)) x)
    (hcA : ∀ x, CNOT.run leftLocal x = (P.localChange⁻¹).val.mulVec x)
    (hcB : ∀ x, CNOT.run rightLocal x = Q.localChange.val.mulVec x) :
    CNOT.linearRun (CNOT.embedLayers (faceEquiv decode).toEmbedding
      (emitCNOTs P Q leftFibers rightFibers rowOrder rowPair colOrder colPair
        leftInverse rightInverse leftLocal rightLocal)).flatten =
      (systematicNormalizer P Q).symm.toLinearMap := by
  have ha := OrderedNativeShear.run_left P decode rowOrder rowPair leftInverse hG jA htA hsA
  have hb := OrderedNativeShear.run_right Q decode colOrder colPair rightInverse hG jB htB hsB
  have hca := emitLocal_run_decoded leftFibers (Equiv.prodComm (B × X) A) (faceEquiv decode)
    leftLocal (P.localChange⁻¹).val hcA
    (leftLine (atAddresses (P.localChange⁻¹).val.mulVecLin)) (fun _ _ _ => rfl)
  have hcb := emitLocal_run_decoded rightFibers (rightLocalPlace X) (faceEquiv decode)
    rightLocal Q.localChange.val hcB
    (rightLine (atAddresses Q.localChange.val.mulVecLin)) (fun _ _ _ => rfl)
  simp only [emitCNOTs, emitCNOTsFromLayout, decode_append, decode_transpose, List.flatten_append,
    CNOT.linearRun_append, ← CNOT.transpose_linearRun_layers, ha, hb, hca, hcb, transpose_leftLine]
  change _ = (rightLine Q.rightChange.toLinearMap).comp
    (leftLine (transpose P.leftChange.symm.toLinearMap))
  rw [Q.rightChange_factors, P.leftChange_inv_factors, transpose_comp, leftLine_comp, rightLine_comp]
  simp only [LinearMap.comp_assoc]

noncomputable section

local instance {ι : Type} [Finite ι] (S T : Set ι) : Fintype (FreeSites S T) := Fintype.ofFinite _

omit [Fintype K] [Fintype K'] [DecidableEq K] [DecidableEq K'] [DecidableEq X] in
/-- Using the emitted Hadamard addresses and any CNOT listing certified by
the binary action gives the same coherent encoder on the logical register. -/
theorem coherent_emit_eq (decode : X ≃ G)
    (leftOrder : Fin a ≃ A) (rightOrder : Fin b ≃ B) (addressOrder : Fin n ≃ X)
    (layers : List (List (CNOT (Face A B X))))
    (h : CNOT.linearRun (CNOT.embedLayers (faceEquiv decode).toEmbedding layers).flatten =
      (systematicNormalizer P Q).symm.toLinearMap) :
    ((coherent (CNOT.runPermutation
        (CNOT.embedLayers (faceEquiv decode).toEmbedding layers).flatten)).toLinearEquiv.toLinearMap).comp
      ((hadamardLayer {p | p ∈ (emitHadamards P Q leftOrder rightOrder addressOrder).map (faceEquiv decode)}).comp
        (zeroPadCoordinates (systematicXSites P Q) (systematicZSites P Q))) =
      (systematicEncode P Q).toLinearMap := by
  have hs : {p | p ∈ (emitHadamards P Q leftOrder rightOrder addressOrder).map (faceEquiv decode)} =
      systematicXSites P Q := Set.ext (mem_decoded_hadamards P Q decode leftOrder rightOrder addressOrder)
  rw [hs, ← prepareCoordinates_eq_hadamardLayer]
  exact congrArg LinearIsometry.toLinearMap
    (systematicEncode_eq_of_circuit P Q (CNOT.embedLayers (faceEquiv decode).toEmbedding layers) h)

end

end QLDPCEncoding.OrderedNativeEncoder
