import QLDPCEncoding.OrderedInverseCircuit

/-!
# Counts for the emitted inverse circuit

Each load or bank instruction lists one gate per group address. Each read
instruction lists one gate for each ordered row and address. These counts
apply to the actual lists without decoding any group element.
-/

namespace QLDPCEncoding.OrderedInverseCircuit

open OrderedTranslationGates OrderedTranslationTerms

variable {A I J X : Type} {a i j n : ℕ}

private theorem sum_constant_map {T : Type} (xs : List T) (c : ℕ) :
    (xs.map (fun _ => c)).sum = xs.length * c := by
  rw [List.map_const', List.sum_replicate_nat]

private theorem sum_rounds {T : Type} (xs : List T) (c t : ℕ) :
    (InverseLayerSchedule.rounds (fun (_ : Bool) (_ : T) => c) xs t).sum =
      t * xs.length * c := by
  induction t with
  | zero => simp [InverseLayerSchedule.rounds]
  | succ t ih =>
    simp [InverseLayerSchedule.rounds, ih, Nat.succ_mul, Nat.add_mul]

private theorem length_readEdges (rows : Fin j ≃ J) (addresses : Fin n ≃ X) :
    (readEdges rows addresses).length = j * n := by
  simp [readEdges, enumerate, List.length_product]

theorem length_flatten_emitSchedule (rows : Fin j ≃ J) (addresses : Fin n ≃ X)
    (mul : X → X → X) (inv : X → X) (right : Bool)
    (U : List (TranslationTerm J J X)) (V : List (TranslationTerm I J X)) (T : ℕ) :
    (emitSchedule rows addresses mul inv right U V T).flatten.length =
      n * (4 * T * U.length + 2 * V.length + 2 * j) := by
  let cost := fun instr : Instruction I J X => (emit rows addresses mul inv right instr).length
  have hmap := InverseLayerSchedule.map_compile cost Instruction.load Instruction.bank Instruction.read U V T
  rw [emitSchedule, List.length_flatten, List.map_map, schedule]
  change ((InverseLayerSchedule.compile Instruction.load Instruction.bank Instruction.read U V T).map cost).sum = _
  rw [hmap]
  simp only [cost, Function.comp_def, emit, List.length_map, length_edges, length_readEdges,
    InverseLayerSchedule.compile, InverseLayerSchedule.pass, List.sum_append, List.sum_reverse,
    List.sum_cons, List.sum_nil, List.map_nil, sum_constant_map, sum_rounds, Nat.zero_add, Nat.add_zero]
  ring

variable [DecidableEq X]

theorem length_shiftedTerms_le (rows : Fin j ≃ J) (columns : Fin i ≃ I) (labels : Fin a ≃ A)
    (generator : A → X) (flip : A → A) (N : Matrix J J Bit) (H : Matrix J A Bit) (C : Matrix A I Bit) :
    (shiftedTerms rows columns labels generator flip N H C).length ≤ j * i * a := by
  simpa only [shiftedTerms, enumerate, List.length_map, List.length_finRange] using
    length_terms_le (enumerate rows) (enumerate columns) (enumerate labels) generator
      (shiftedWeight (enumerate rows) flip N H C)

theorem emitNativeInverse_bounds (rows : Fin j ≃ J) (columns : Fin i ≃ I) (labels : Fin a ≃ A)
    (addresses : Fin n ≃ X) (generator : A → X) (flip : A → A) (N : Matrix J J Bit) (H : Matrix J A Bit)
    (pivot : Matrix A J Bit) (load : Matrix A I Bit) (mul : X → X → X) (inv : X → X)
    (right : Bool) (T : ℕ) :
    let output := emitNativeInverse rows columns labels addresses generator flip N H pivot load mul inv right T
    let rounds := 4 * T * (j * j * a) + 2 * (j * i * a)
    output.length ≤ rounds + 2 ∧ output.flatten.length ≤ n * (rounds + 2 * j) := by
  let U := shiftedTerms rows rows labels generator flip N H pivot
  let V := shiftedTerms rows columns labels generator flip N H load
  have hU : U.length ≤ j * j * a := length_shiftedTerms_le rows rows labels generator flip N H pivot
  have hV : V.length ≤ j * i * a := length_shiftedTerms_le rows columns labels generator flip N H load
  have hcount := Nat.add_le_add (Nat.mul_le_mul_left (4 * T) hU) (Nat.mul_le_mul_left 2 hV)
  constructor
  · exact (length_emitSchedule rows addresses mul inv right U V T).le.trans (Nat.add_le_add_right hcount 2)
  · exact (length_flatten_emitSchedule rows addresses mul inv right U V T).le.trans
      (Nat.mul_le_mul_left n (Nat.add_le_add_right hcount (2 * j)))

end QLDPCEncoding.OrderedInverseCircuit
