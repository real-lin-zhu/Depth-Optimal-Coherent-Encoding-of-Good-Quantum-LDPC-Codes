import QLDPCEncoding.CircuitReference
import QLDPCEncoding.ParallelLineCircuit

/-!
# Layered linear addition with clean workspace

The input is preserved and the target can start with any value. An
intermediate register for a composition is cleared by repeating the
first addition after use.
-/

namespace QLDPCEncoding

noncomputable section

abbrev AdditionWires (I J W : Type) := I ⊕ (J ⊕ W)

def additionWord {I J W : Type} (x : Bits I) (y : Bits J) (w : Bits W) : Bits (AdditionWires I J W) :=
  Sum.elim x (Sum.elim y w)

structure CleanAddition {I J : Type} [DecidableEq I] [DecidableEq J]
    (T : Bits I →ₗ[Bit] Bits J) (W : Type) [DecidableEq W] where
  layers : List (List (CNOT (AdditionWires I J W)))
  valid : CNOT.ValidLayers layers
  run : ∀ x y, CNOT.run layers.flatten (additionWord x y 0) = additionWord x (y + T x) 0

namespace CleanAddition

variable {I J K U V : Type} [DecidableEq I] [DecidableEq J] [DecidableEq K] [DecidableEq U] [DecidableEq V]

private def firstPlacement : AdditionWires I J U ↪ AdditionWires I K (J ⊕ (U ⊕ V)) where
  toFun := Sum.elim Sum.inl (Sum.elim (fun j => .inr (.inr (.inl j))) (fun u => .inr (.inr (.inr (.inl u)))))
  inj' := by
    rintro (i | j | u) (i' | j' | u') h <;> simpa using h

private def nextPlacement : AdditionWires J K V ↪ AdditionWires I K (J ⊕ (U ⊕ V)) where
  toFun := Sum.elim (fun j => .inr (.inr (.inl j))) (Sum.elim (fun k => .inr (.inl k))
    (fun v => .inr (.inr (.inr (.inr v)))))
  inj' := by
    rintro (j | k | v) (j' | k' | v') h <;> simpa using h

private def compositionWord (x : Bits I) (y : Bits K) (z : Bits J) (u : Bits U) (v : Bits V) :
    Bits (AdditionWires I K (J ⊕ (U ⊕ V))) :=
  additionWord x y (additionWord z u v)

private theorem run_firstPlacement {T : Bits I →ₗ[Bit] Bits J} (A : CleanAddition T U)
    (x : Bits I) (y : Bits K) (z : Bits J) (v : Bits V) :
    CNOT.run (CNOT.embedLayers (firstPlacement (K := K) (V := V)) A.layers).flatten
      (compositionWord x y z 0 v) = compositionWord x y (z + T x) 0 v := by
  rw [CNOT.flatten_embedLayers]
  let e : AdditionWires I J U ↪ AdditionWires I K (J ⊕ (U ⊕ V)) := firstPlacement
  let s := compositionWord x y z (0 : Bits U) v
  have hword : s ∘ e = additionWord x z (0 : Bits U) := by
    funext w
    rcases w with i | j | u <;> rfl
  have he := CNOT.run_embed e A.layers.flatten s
  rw [hword, A.run] at he
  funext w
  rcases w with i | k | j | u | v
  · exact congrFun he (Sum.inl i)
  · apply CNOT.run_embed_off
    rintro ⟨w, hw⟩
    rcases w with i | j | u <;> cases hw
  · exact congrFun he (Sum.inr (Sum.inl j))
  · exact congrFun he (Sum.inr (Sum.inr u))
  · apply CNOT.run_embed_off
    rintro ⟨w, hw⟩
    rcases w with i | j | u <;> cases hw

private theorem run_nextPlacement {S : Bits J →ₗ[Bit] Bits K} (B : CleanAddition S V)
    (x : Bits I) (y : Bits K) (z : Bits J) (u : Bits U) :
    CNOT.run (CNOT.embedLayers (nextPlacement (I := I) (U := U)) B.layers).flatten
      (compositionWord x y z u 0) = compositionWord x (y + S z) z u 0 := by
  rw [CNOT.flatten_embedLayers]
  let e : AdditionWires J K V ↪ AdditionWires I K (J ⊕ (U ⊕ V)) := nextPlacement
  let s := compositionWord x y z u (0 : Bits V)
  have hword : s ∘ e = additionWord z y (0 : Bits V) := by
    funext w
    rcases w with j | k | v <;> rfl
  have he := CNOT.run_embed e B.layers.flatten s
  rw [hword, B.run] at he
  funext w
  rcases w with i | k | j | u | v
  · apply CNOT.run_embed_off
    rintro ⟨w, hw⟩
    rcases w with j | k | v <;> cases hw
  · exact congrFun he (Sum.inr (Sum.inl k))
  · exact congrFun he (Sum.inl j)
  · apply CNOT.run_embed_off
    rintro ⟨w, hw⟩
    rcases w with j | k | v <;> cases hw
  · exact congrFun he (Sum.inr (Sum.inr v))

variable {T : Bits I →ₗ[Bit] Bits J} {S : Bits J →ₗ[Bit] Bits K}

/-- Compute the intermediate value, add the output, and clear that value. -/
def composeLayers (A : List (List (CNOT (AdditionWires I J U))))
    (B : List (List (CNOT (AdditionWires J K V)))) :=
  CNOT.embedLayers firstPlacement A ++ CNOT.embedLayers nextPlacement B ++
    CNOT.embedLayers firstPlacement A

def compose (A : CleanAddition T U) (B : CleanAddition S V) : CleanAddition (S.comp T) (J ⊕ (U ⊕ V)) where
  layers := CNOT.embedLayers firstPlacement A.layers ++ CNOT.embedLayers nextPlacement B.layers ++
    CNOT.embedLayers firstPlacement A.layers
  valid := by
    intro layer hl
    simp only [List.mem_append] at hl
    rcases hl with (ha | hb) | ha
    · exact CNOT.embedLayers_valid _ A.valid _ ha
    · exact CNOT.embedLayers_valid _ B.valid _ hb
    · exact CNOT.embedLayers_valid _ A.valid _ ha
  run x y := by
    simp only [List.flatten_append, CNOT.run_append]
    have hzero : (0 : Bits (J ⊕ (U ⊕ V))) = additionWord (0 : Bits J) (0 : Bits U) (0 : Bits V) := by
      funext w
      rcases w with j | u | v <;> rfl
    have h₁ := run_firstPlacement A x y 0 (0 : Bits V)
    have h₂ := run_nextPlacement B x y (T x) (0 : Bits U)
    have h₃ := run_firstPlacement A x (y + S (T x)) (T x) (0 : Bits V)
    simp only [compositionWord, zero_add, binary_add_self] at h₁ h₂ h₃
    rw [hzero, h₁, h₂, h₃] <;> rfl

theorem compose_resources (A : CleanAddition T U) (B : CleanAddition S V) :
    (A.compose B).layers.flatten.length = 2 * A.layers.flatten.length + B.layers.flatten.length ∧
      (A.compose B).layers.length = 2 * A.layers.length + B.layers.length := by
  constructor
  · simp only [compose, List.flatten_append, List.length_append, CNOT.embedLayers_gateCount]
    omega
  · simp only [compose, List.length_append, CNOT.embedLayers_depth]
    omega

section RegisterPlacement

variable {I' J' : Type} [DecidableEq I'] [DecidableEq J']

/-- Assign a new address to each input or target wire. -/
def reindex (A : CleanAddition T U) (eI : I ≃ I') (eJ : J ≃ J') :
    CleanAddition ((LinearEquiv.funCongrLeft Bit Bit eJ.symm).toLinearMap.comp
      (T.comp (LinearEquiv.funCongrLeft Bit Bit eI).toLinearMap)) U where
  layers := CNOT.embedLayers (eI.sumCongr (eJ.sumCongr (Equiv.refl U))).toEmbedding A.layers
  valid := CNOT.embedLayers_valid _ A.valid
  run x y := by
    rw [CNOT.flatten_embedLayers]
    let e := eI.sumCongr (eJ.sumCongr (Equiv.refl U))
    let w := additionWord x y (0 : Bits U)
    have hword : w ∘ e = additionWord (x ∘ eI) (y ∘ eJ) (0 : Bits U) := by
      funext p
      rcases p with i | j | u <;> rfl
    have he := CNOT.run_embed e.toEmbedding A.layers.flatten w
    change _ = CNOT.run A.layers.flatten (w ∘ e) at he
    rw [hword, A.run] at he
    funext p
    obtain ⟨p, rfl⟩ := e.surjective p
    rcases p with i | j | u
    · exact congrFun he (Sum.inl i)
    · change _ = y (eJ j) + T (x ∘ eI) (eJ.symm (eJ j))
      rw [Equiv.symm_apply_apply]
      exact congrFun he (Sum.inr (Sum.inl j))
    · exact congrFun he (Sum.inr (Sum.inr u))

theorem reindex_resources (A : CleanAddition T U) (eI : I ≃ I') (eJ : J ≃ J') :
    (A.reindex eI eJ).layers.flatten.length = A.layers.flatten.length ∧
      (A.reindex eI eJ).layers.length = A.layers.length :=
  ⟨CNOT.embedLayers_gateCount _ _, CNOT.embedLayers_depth _ _⟩

/-- Place a circuit on the input and target alone, with an empty workspace. -/
def ofTwoRegisters (layers : List (List (CNOT (I ⊕ J)))) (hvalid : CNOT.ValidLayers layers)
    (hrun : ∀ x y, CNOT.run layers.flatten (Sum.elim x y) = Sum.elim x (y + T x)) :
    CleanAddition T Empty where
  layers := CNOT.embedLayers ((Equiv.refl I).sumCongr (Equiv.sumEmpty J Empty).symm).toEmbedding layers
  valid := CNOT.embedLayers_valid _ hvalid
  run x y := by
    rw [CNOT.flatten_embedLayers]
    let e := (Equiv.refl I).sumCongr (Equiv.sumEmpty J Empty).symm
    let w := additionWord x y (0 : Bits Empty)
    have hword : w ∘ e = Sum.elim x y := by
      funext p
      cases p <;> rfl
    have he := CNOT.run_embed e.toEmbedding layers.flatten w
    change _ = CNOT.run layers.flatten (w ∘ e) at he
    rw [hword, hrun] at he
    funext p
    obtain ⟨p, rfl⟩ := e.surjective p
    cases p <;> exact congrFun he _

theorem ofTwoRegisters_resources (layers : List (List (CNOT (I ⊕ J)))) (hvalid : CNOT.ValidLayers layers)
    (hrun : ∀ x y, CNOT.run layers.flatten (Sum.elim x y) = Sum.elim x (y + T x)) :
    (ofTwoRegisters layers hvalid hrun).layers.flatten.length = layers.flatten.length ∧
      (ofTwoRegisters layers hvalid hrun).layers.length = layers.length :=
  ⟨CNOT.embedLayers_gateCount _ _, CNOT.embedLayers_depth _ _⟩

end RegisterPlacement

section Subregisters

variable {I' U' : Type} [DecidableEq I'] [DecidableEq U']

private def registerEmbedding (eI : I ↪ I') (eU : U ↪ U') : AdditionWires I J U ↪ AdditionWires I' J U' where
  toFun := Sum.elim (Sum.inl ∘ eI) (Sum.elim (fun j => .inr (.inl j)) (fun u => .inr (.inr (eU u))))
  inj' := by
    rintro (i | j | u) (i' | j' | u') h
    · exact congrArg Sum.inl (eI.injective (Sum.inl.inj h))
    · cases h
    · cases h
    · cases h
    · exact congrArg (fun j => Sum.inr (Sum.inl j)) (Sum.inl.inj (Sum.inr.inj h))
    · cases h
    · cases h
    · cases h
    · exact congrArg (fun u => Sum.inr (Sum.inr u)) (eU.injective (Sum.inr.inj (Sum.inr.inj h)))

/-- Run on a specified subset of the input and workspace registers. -/
def onSubregisters (A : CleanAddition T U) (eI : I ↪ I') (eU : U ↪ U') :
    CleanAddition (T.comp (LinearMap.funLeft Bit Bit eI)) U' where
  layers := CNOT.embedLayers (registerEmbedding eI eU) A.layers
  valid := CNOT.embedLayers_valid _ A.valid
  run x y := by
    rw [CNOT.flatten_embedLayers]
    let e := registerEmbedding (J := J) eI eU
    let w := additionWord x y (0 : Bits U')
    have hw : w ∘ e = additionWord (x ∘ eI) y (0 : Bits U) := by
      funext p
      rcases p with i | j | u <;> rfl
    have he := CNOT.run_embed e A.layers.flatten w
    rw [hw, A.run] at he
    funext p
    rcases p with i | j | u
    · by_cases hi : i ∈ Set.range eI
      · obtain ⟨i₀, rfl⟩ := hi
        exact congrFun he (Sum.inl i₀)
      · apply CNOT.run_embed_off
        rintro ⟨p, hp⟩
        rcases p with i₀ | j | u
        · exact hi ⟨i₀, Sum.inl.inj hp⟩
        · cases hp
        · cases hp
    · exact congrFun he (Sum.inr (Sum.inl j))
    · by_cases hu : u ∈ Set.range eU
      · obtain ⟨u₀, rfl⟩ := hu
        exact congrFun he (Sum.inr (Sum.inr u₀))
      · apply CNOT.run_embed_off
        rintro ⟨p, hp⟩
        rcases p with i | j | u₀
        · cases hp
        · cases hp
        · exact hu ⟨u₀, Sum.inr.inj (Sum.inr.inj hp)⟩

theorem onSubregisters_resources (A : CleanAddition T U) (eI : I ↪ I') (eU : U ↪ U') :
    (A.onSubregisters eI eU).layers.flatten.length = A.layers.flatten.length ∧
      (A.onSubregisters eI eU).layers.length = A.layers.length :=
  ⟨CNOT.embedLayers_gateCount _ _, CNOT.embedLayers_depth _ _⟩

variable {T' : Bits I →ₗ[Bit] Bits J}

/-- Add two maps into the same target while reusing their clean work register. -/
def add (A : CleanAddition T U) (B : CleanAddition T' U) : CleanAddition (T + T') U where
  layers := A.layers ++ B.layers
  valid := by
    intro layer h
    exact (List.mem_append.mp h).elim (A.valid layer) (B.valid layer)
  run x y := by
    rw [List.flatten_append, CNOT.run_append, A.run, B.run]
    simp only [LinearMap.add_apply, add_assoc]

theorem add_resources (A : CleanAddition T U) (B : CleanAddition T' U) :
    (A.add B).layers.flatten.length = A.layers.flatten.length + B.layers.flatten.length ∧
      (A.add B).layers.length = A.layers.length + B.layers.length := by
  simp only [add, List.flatten_append, List.length_append, and_self]

end Subregisters

section Parallel

variable (L : Type) [Fintype L] [DecidableEq L]

def fiberMap (T : Bits I →ₗ[Bit] Bits J) : Bits (L × I) →ₗ[Bit] Bits (L × J) where
  toFun x p := T (fun i => x (p.1, i)) p.2
  map_add' x y := by
    funext p
    exact congrFun (T.map_add (fun i => x (p.1, i)) (fun i => y (p.1, i))) p.2
  map_smul' a x := by
    funext p
    exact congrFun (T.map_smul a (fun i => x (p.1, i))) p.2

private def distributeWires : L × AdditionWires I J U ≃ AdditionWires (L × I) (L × J) (L × U) :=
  (Equiv.prodSumDistrib L I (J ⊕ U)).trans ((Equiv.refl _).sumCongr (Equiv.prodSumDistrib L J U))

/-- Run independent copies of the same circuit on each line. -/
def parallelOn {L : Type} [DecidableEq L] (ls : List L) (hn : ls.Nodup)
    (ha : ∀ i, i ∈ ls) (A : CleanAddition T U) : CleanAddition (fiberMap L T) (L × U) where
  layers := CNOT.embedLayers (distributeWires L).toEmbedding (CNOT.parallelOn ls A.layers)
  valid := CNOT.embedLayers_valid _ (CNOT.parallelOn_valid ls hn A.valid)
  run x y := by
    rw [CNOT.flatten_embedLayers]
    let e : L × AdditionWires I J U ≃ _ := distributeWires L
    let w := additionWord x y (0 : Bits (L × U))
    have he := CNOT.run_embed e.toEmbedding (CNOT.parallelOn ls A.layers).flatten w
    change _ = CNOT.run (CNOT.parallelOn ls A.layers).flatten (w ∘ e) at he
    funext p
    obtain ⟨⟨l, u⟩, rfl⟩ := e.surjective p
    have hf := CNOT.run_parallelOn ls hn ha A.layers (w ∘ e) l
    have hword : (w ∘ e) ∘ CNOT.fiberPlacement l =
        additionWord (fun i => x (l, i)) (fun j => y (l, j)) (0 : Bits U) := by
      funext s
      rcases s with i | j | b <;> rfl
    rw [hword, A.run] at hf
    have hg := (congrFun he (l, u)).trans (congrFun hf u)
    rcases u with i | j | b <;> exact hg


theorem parallelOn_resources {L : Type} [DecidableEq L] (ls : List L) (hn : ls.Nodup)
    (ha : ∀ i, i ∈ ls) (A : CleanAddition T U) :
    (A.parallelOn ls hn ha).layers.flatten.length = ls.length * A.layers.flatten.length ∧
    (A.parallelOn ls hn ha).layers.length = A.layers.length := by
  simp only [parallelOn, CNOT.embedLayers_gateCount, CNOT.parallelOn_gateCount,
    CNOT.embedLayers_depth, CNOT.parallelOn_depth, and_self]

def parallel (A : CleanAddition T U) : CleanAddition (fiberMap L T) (L × U) :=
  A.parallelOn _ (Finset.univ : Finset L).nodup_toList (by simp)

theorem parallel_resources (A : CleanAddition T U) :
    (A.parallel L).layers.flatten.length = Fintype.card L * A.layers.flatten.length ∧
      (A.parallel L).layers.length = A.layers.length := by
  simpa only [parallel, Finset.length_toList, Finset.card_univ] using
    A.parallelOn_resources _ (Finset.univ : Finset L).nodup_toList (by simp)

end Parallel

end CleanAddition

end

end QLDPCEncoding
