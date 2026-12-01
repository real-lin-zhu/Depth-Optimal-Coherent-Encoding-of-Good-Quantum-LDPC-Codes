import QLDPCEncoding.OrderedTranslationGates
import QLDPCEncoding.PairedLineCircuit

/-!
# Addressed gates for the ordered inverse schedule

The compact instructions retain the alternating bank names until the
address scan. These scans expand only the gates in the indicated load,
round or read layer. Within one layer the emitted gates are a permutation
of the matching gates, and have the same bit action.
-/

namespace QLDPCEncoding.OrderedInverseCircuit

open OrderedTranslationGates
open CNOTProgram

inductive Instruction (I J X : Type) where
  | load (term : TranslationTerm I J X)
  | bank (swap : Bool) (term : TranslationTerm J J X)
  | read (swap : Bool)

variable {I J X G : Type} {n j : ℕ}

def schedule (U : List (TranslationTerm J J X)) (V : List (TranslationTerm I J X)) (T : ℕ) :
    List (Instruction I J X) :=
  InverseLayerSchedule.compile Instruction.load Instruction.bank Instruction.read U V T

theorem length_schedule (U : List (TranslationTerm J J X)) (V : List (TranslationTerm I J X)) (T : ℕ) :
    (schedule U V T).length = 4 * T * U.length + 2 * V.length + 2 :=
  InverseLayerSchedule.length_compile _ _ _ U V T

def loadGate {S D : Type} (e : D × S) : CNOT (Wires S D) :=
  ⟨.inl e.2, .inr (.inr (.inl e.1)), by simp⟩

def bankGate {S D : Type} (swap : Bool) (e : D × D) : CNOT (Wires S D) :=
  if swap then ⟨.inr (.inr (.inl e.2)), .inr (.inr (.inr e.1)), by simp⟩
  else ⟨.inr (.inr (.inr e.2)), .inr (.inr (.inl e.1)), by simp⟩

def readGate {S D : Type} (swap : Bool) (e : D × D) : CNOT (Wires S D) :=
  if swap then ⟨.inr (.inr (.inl e.2)), .inr (.inl e.1), by simp⟩
  else ⟨.inr (.inr (.inr e.2)), .inr (.inl e.1), by simp⟩

def emit (rowOrder : Fin j ≃ J) (addressOrder : Fin n ≃ X)
    (mul : X → X → X) (inv : X → X) (right : Bool) :
    Instruction I J X → List (CNOT (Wires (I × X) (J × X)))
  | .load term => (edges addressOrder mul inv right term).map loadGate
  | .bank b term => (edges addressOrder mul inv right term).map (bankGate b)
  | .read b => (readEdges rowOrder addressOrder).map (readGate b)

def emitSchedule (rowOrder : Fin j ≃ J) (addressOrder : Fin n ≃ X)
    (mul : X → X → X) (inv : X → X) (right : Bool)
    (U : List (TranslationTerm J J X)) (V : List (TranslationTerm I J X)) (T : ℕ) :
    List (List (CNOT (Wires (I × X) (J × X)))) :=
  (schedule U V T).map (emit rowOrder addressOrder mul inv right)

theorem length_emitSchedule (rowOrder : Fin j ≃ J) (addressOrder : Fin n ≃ X)
    (mul : X → X → X) (inv : X → X) (right : Bool)
    (U : List (TranslationTerm J J X)) (V : List (TranslationTerm I J X)) (T : ℕ) :
    (emitSchedule rowOrder addressOrder mul inv right U V T).length =
      4 * T * U.length + 2 * V.length + 2 := by
  simp only [emitSchedule, List.length_map, length_schedule]

def emitNativeInverse {A : Type} {a i : ℕ} [DecidableEq X]
    (rowOrder : Fin j ≃ J) (inputOrder : Fin i ≃ I) (labelOrder : Fin a ≃ A)
    (addressOrder : Fin n ≃ X) (generator : A → X) (flip : A → A)
    (N : Matrix J J Bit) (H : Matrix J A Bit) (pivotColumns : Matrix A J Bit)
    (loadColumns : Matrix A I Bit) (mul : X → X → X) (inv : X → X) (right : Bool) (T : ℕ) :
    List (List (CNOT (Wires (I × X) (J × X)))) :=
  emitSchedule rowOrder addressOrder mul inv right
    (OrderedTranslationTerms.shiftedTerms rowOrder rowOrder labelOrder generator flip N H pivotColumns)
    (OrderedTranslationTerms.shiftedTerms rowOrder inputOrder labelOrder generator flip N H loadColumns) T

def wireEquiv (decode : X ≃ G) : Wires (I × X) (J × X) ≃ Wires (I × G) (J × G) :=
  let src := (Equiv.refl I).prodCongr decode
  let dst := (Equiv.refl J).prodCongr decode
  src.sumCongr (dst.sumCongr (dst.sumCongr dst))

private theorem loadGate_decode (decode : X ≃ G) (e : Edge I J X) :
    CNOT.embed (wireEquiv decode).toEmbedding (loadGate e) = loadGate (decodeEdge decode e) := rfl

private theorem bankGate_decode (decode : X ≃ G) (b : Bool) (e : Edge J J X) :
    CNOT.embed (wireEquiv (I := I) decode).toEmbedding (bankGate b e) =
      bankGate b (decodeEdge decode e) := by cases b <;> rfl

private theorem readGate_decode (decode : X ≃ G) (b : Bool) (e : Edge J J X) :
    CNOT.embed (wireEquiv (I := I) decode).toEmbedding (readGate b e) =
      readGate b (decodeEdge decode e) := by cases b <;> rfl

section Compare

variable [Group G] [Fintype G] [Fintype J] [DecidableEq I] [DecidableEq J] [DecidableEq G]

noncomputable def interpret (right : Bool) (decode : X ≃ G) :
    Instruction I J X → Layer (I × G) (J × G)
  | .load t => .load (matching right (OrderedTranslationTerms.decodeTerm decode t))
  | .bank b t => .bank b (matching right (OrderedTranslationTerms.decodeTerm decode t))
  | .read b => .read b

omit [Fintype J] [DecidableEq I] [DecidableEq J] [DecidableEq G] in
theorem interpret_schedule (right : Bool) (decode : X ≃ G)
    (U : List (TranslationTerm J J X)) (V : List (TranslationTerm I J X)) (T : ℕ) :
    (schedule U V T).map (interpret right decode) =
      CNOTProgram.inverseAdder (U.map (matching right ∘ OrderedTranslationTerms.decodeTerm decode))
        (V.map (matching right ∘ OrderedTranslationTerms.decodeTerm decode)) T := by
  unfold schedule CNOTProgram.inverseAdder
  rw [InverseLayerSchedule.map_compile, InverseLayerSchedule.compile_map_inputs]
  rfl

omit [Group G] [DecidableEq I] [DecidableEq J] [DecidableEq G] in
private theorem emit_load_eq (m : Matching (I × G) (J × G)) :
    (Layer.load m).emit = m.edges.toList.map loadGate := rfl

omit [Group G] [DecidableEq I] [DecidableEq J] [DecidableEq G] in
private theorem emit_bank_eq (b : Bool) (m : Matching (J × G) (J × G)) :
    (Layer.bank (I := I × G) b m).emit = m.edges.toList.map (bankGate b) := by cases b <;> rfl

omit [Group G] [DecidableEq I] [DecidableEq J] [DecidableEq G] in
private theorem emit_read_eq (b : Bool) :
    (Layer.read (I := I × G) (J := J × G) b).emit =
      (Matching.ofEquiv (Equiv.refl (J × G))).edges.toList.map (readGate b) := by cases b <;> rfl

omit [DecidableEq I] [DecidableEq J] [DecidableEq G] in
theorem decoded_emit_perm (rowOrder : Fin j ≃ J) (addressOrder : Fin n ≃ X)
    (mul : X → X → X) (inv : X → X) (right : Bool)
    (decode : X ≃ G) (hmul : ∀ x y, decode (mul x y) = decode x * decode y)
    (hinv : ∀ x, decode (inv x) = (decode x)⁻¹) (l : Instruction I J X) :
    ((emit rowOrder addressOrder mul inv right l).map (CNOT.embed (wireEquiv decode).toEmbedding)).Perm
      (interpret right decode l).emit := by
  cases l with
  | load t =>
    have hp := (decoded_edges_perm addressOrder mul inv right decode hmul hinv t).map loadGate
    simpa only [emit, interpret, emit_load_eq, List.map_map, Function.comp_def, loadGate_decode]
      using hp
  | bank b t =>
    have hp := (decoded_edges_perm addressOrder mul inv right decode hmul hinv t).map (bankGate (S := I × G) b)
    simpa only [emit, interpret, emit_bank_eq, List.map_map, Function.comp_def, bankGate_decode]
      using hp
  | read b =>
    have hp := (decoded_readEdges_perm rowOrder addressOrder decode).map (readGate (S := I × G) b)
    simpa only [emit, interpret, emit_read_eq, List.map_map, Function.comp_def, readGate_decode]
      using hp

omit [Group G] in
private theorem run_perm_emit (l : Layer (I × G) (J × G)) (gates : List (CNOT (Wires (I × G) (J × G))))
    (hp : gates.Perm l.emit) (x : Bits (Wires (I × G) (J × G))) :
    CNOT.run gates x = CNOT.run l.emit x := by
  unfold CNOT.run
  apply hp.foldl_eq' _ x
  intro a ha b hb v
  by_cases h : a = b
  · rw [h]
  have hd := Layer.emit_gates_disjoint l (hp.mem_iff.mp ha) (hp.mem_iff.mp hb) h
  funext q
  simp only [CNOT.apply, hd.2.2.2, hd.2.2.1.symm, if_false, add_zero]
  abel

theorem run_decoded_layers (rowOrder : Fin j ≃ J) (addressOrder : Fin n ≃ X)
    (mul : X → X → X) (inv : X → X) (right : Bool)
    (decode : X ≃ G) (hmul : ∀ x y, decode (mul x y) = decode x * decode y)
    (hinv : ∀ x, decode (inv x) = (decode x)⁻¹) (ls : List (Instruction I J X))
    (x : Bits (Wires (I × G) (J × G))) :
    CNOT.run (CNOT.embedLayers (wireEquiv decode).toEmbedding
      (ls.map (emit rowOrder addressOrder mul inv right))).flatten x =
      CNOTProgram.wirePermutation (ls.map (interpret right decode)) x := by
  rw [← CNOTProgram.run_emit]
  induction ls generalizing x with
  | nil => rfl
  | cons l ls ih =>
    change CNOT.run (((emit rowOrder addressOrder mul inv right l).map
      (CNOT.embed (wireEquiv decode).toEmbedding)) ++ _) x =
        CNOT.run ((interpret right decode l).emit ++ _) x
    simp only [CNOT.run_append]
    rw [run_perm_emit _ _ (decoded_emit_perm rowOrder addressOrder mul inv right decode hmul hinv l)]
    exact ih _

theorem decoded_layers_valid (rowOrder : Fin j ≃ J) (addressOrder : Fin n ≃ X)
    (mul : X → X → X) (inv : X → X) (right : Bool)
    (decode : X ≃ G) (hmul : ∀ x y, decode (mul x y) = decode x * decode y)
    (hinv : ∀ x, decode (inv x) = (decode x)⁻¹) (ls : List (Instruction I J X)) :
    CNOT.ValidLayers (CNOT.embedLayers (wireEquiv decode).toEmbedding
      (ls.map (emit rowOrder addressOrder mul inv right))) := by
  intro layer hl
  rw [CNOT.embedLayers, List.map_map] at hl
  obtain ⟨l, _, rfl⟩ := List.mem_map.mp hl
  have hp := decoded_emit_perm rowOrder addressOrder mul inv right decode hmul hinv l
  have hvalid := (CNOTProgram.emit_valid [interpret right decode l])
    (interpret right decode l).emit (by simp [CNOTProgram.emit])
  exact (hp.pairwise_iff (fun hd => ⟨hd.1.symm, hd.2.1.symm, hd.2.2.2.symm, hd.2.2.1.symm⟩)).mpr hvalid

private theorem linear_of_perm {S D : Type} [DecidableEq D] (a b : SparseLayers S D)
    (h : a.Perm b) : a.linear = b.linear := by
  have hf (ls : SparseLayers S D) : ls.linear = (ls.map Matching.linear).sum := by
    induction ls with
    | nil => rfl
    | cons m ls ih => simp [SparseLayers.linear, ih]
  rw [hf, hf]
  exact (h.map Matching.linear).sum_eq

variable [Fintype I]

/-- Choosing a fixed order for the sparse coefficients preserves the exact
action of the original inverse-adder circuit on all four registers. -/
theorem run_emitSchedule_of_perm (rowOrder : Fin j ≃ J) (addressOrder : Fin n ≃ X)
    (mul : X → X → X) (inv : X → X) (right : Bool)
    (decode : X ≃ G) (hmul : ∀ x y, decode (mul x y) = decode x * decode y)
    (hinv : ∀ x, decode (inv x) = (decode x)⁻¹)
    (M : (Matrix J J (MonoidAlgebra Bit G))ˣ) (W : Matrix J I (MonoidAlgebra Bit G))
    (U : List (TranslationTerm J J X)) (V : List (TranslationTerm I J X))
    (hU : (U.map (OrderedTranslationTerms.decodeTerm decode)).Perm
      (translationTerms ((inverseAugmentationUnit M).val * M.val)))
    (hV : (V.map (OrderedTranslationTerms.decodeTerm decode)).Perm
      (translationTerms ((inverseAugmentationUnit M).val * W)))
    (T : ℕ) (x : Bits (Wires (I × G) (J × G))) :
    CNOT.run (CNOT.embedLayers (wireEquiv decode).toEmbedding
      (emitSchedule rowOrder addressOrder mul inv right U V T)).flatten x =
      wirePermutation (if right then rightTranslationInverseAdder M W T else translationInverseAdder M W T) x := by
  let N := inverseAugmentationUnit M
  let R : SparseLayers (J × G) (J × G) := (translationTerms (N.val * M.val)).map (matching right)
  let S : SparseLayers (I × G) (J × G) := (translationTerms (N.val * W)).map (matching right)
  have hR : SparseLayers.linear (U.map (matching right ∘ OrderedTranslationTerms.decodeTerm decode)) = R.linear := by
    apply linear_of_perm
    rw [← List.map_map]
    exact hU.map _
  have hS : SparseLayers.linear (V.map (matching right ∘ OrderedTranslationTerms.decodeTerm decode)) = S.linear := by
    apply linear_of_perm
    rw [← List.map_map]
    exact hV.map _
  have hprog : (if right then rightTranslationInverseAdder M W T else translationInverseAdder M W T) =
      inverseAdder R S T := by
    cases right <;> rfl
  rw [emitSchedule, run_decoded_layers rowOrder addressOrder mul inv right decode hmul hinv,
    interpret_schedule, hprog]
  change stateEquiv.symm (run _ (stateEquiv x)) = stateEquiv.symm (run _ (stateEquiv x))
  congr 1
  rcases stateEquiv x with ⟨input, target, work⟩
  rw [run_inverseAdder, run_inverseAdder, hR, hS]

end Compare

section Native

variable {A : Type} {a i : ℕ}
  [Group G] [Fintype G] [Fintype A] [Fintype J]
  [DecidableEq A] [DecidableEq J] [DecidableEq G] [DecidableEq X]
  {L : PairedLabels A G} {H : Matrix J A Bit}

/-- The native pivot and complement columns produce the exact matching
program using the inverse of their fixed binary augmentation matrix. -/
theorem run_emitNativeInverse (P : SystematicNativePivot L H)
    (rowOrder : Fin j ≃ J) (inputOrder : Fin i ≃ ↥P.inputLabels) (labelOrder : Fin a ≃ A)
    (addressOrder : Fin n ≃ X) (generator : A → X) (N : Matrix J J Bit)
    (hN : N * ((H.submatrix id L.inverse) * P.localChange.val.submatrix id P.second) = 1)
    (mul : X → X → X) (inv : X → X) (right : Bool)
    (decode : X ≃ G) (hgen : ∀ a, decode (generator a) = L.generator a)
    (hmul : ∀ x y, decode (mul x y) = decode x * decode y)
    (hinv : ∀ x, decode (inv x) = (decode x)⁻¹)
    (T : ℕ) (x : Bits (Wires (↥P.inputLabels × G) (J × G))) :
    CNOT.run (CNOT.embedLayers (wireEquiv decode).toEmbedding
      (emitNativeInverse rowOrder inputOrder labelOrder addressOrder generator L.inverse N H
        (P.localChange.val.submatrix id P.second) (P.localChange.val.submatrix id Subtype.val)
        mul inv right T)).flatten x =
      wirePermutation (if right then rightTranslationInverseAdder P.pivot P.loadBlock T
        else P.inverseProgram T) x := by
  have h := OrderedTranslationTerms.inverseAugmentation_eq_of_local P N hN
  exact run_emitSchedule_of_perm rowOrder addressOrder mul inv right decode hmul hinv
    P.pivot P.loadBlock _ _
    (OrderedTranslationTerms.round_terms_perm P decode rowOrder labelOrder generator hgen N h)
    (OrderedTranslationTerms.load_terms_perm P decode rowOrder inputOrder labelOrder generator hgen N h) T x

end Native

end QLDPCEncoding.OrderedInverseCircuit
