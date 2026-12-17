import QLDPCEncoding.InPlaceAddition
import QLDPCEncoding.BorrowedInverse

namespace QLDPCEncoding.BorrowedReadout
noncomputable section
variable {I J W : Type} [Fintype I] [Fintype J]
  [DecidableEq I] [DecidableEq J] [DecidableEq W]

abbrev Bank (I J W : Type) := AdditionWires I J W
abbrev Wire (I J W : Type) := AdditionWires I J (Bank I J W)

def load : GatePlacement I I (Wire I J W) where
  control := ⟨Sum.inl, Sum.inl_injective⟩
  target := ⟨fun i => .inr (.inr (.inl i)), by intro a b h; simpa using h⟩
  separate := fun _ _ => Sum.inl_ne_inr

def readout : GatePlacement J J (Wire I J W) where
  control := ⟨fun j => .inr (.inr (.inr (.inl j))), by intro a b h; simpa using h⟩
  target := ⟨fun j => .inr (.inl j), by intro a b h; simpa using h⟩
  separate := fun _ _ h => Sum.inr_ne_inl (Sum.inr.inj h)

def place : Bank I J W ↪ Wire I J W :=
  ⟨fun w => .inr (.inr w), by intro a b h; simpa using h⟩

def copy (I : Type) [Fintype I] [DecidableEq I] := Matching.ofEquiv (Equiv.refl I)

def inject (x : Bits I) : Bits (Bank I J W) := additionWord x 0 0

def pick (w : Bits (Bank I J W)) : Bits J := fun j => w (.inr (.inl j))

omit [Fintype J] in
private theorem runLoad (x : Bits I) (y : Bits J) (w : Bits (Bank I J W)) :
    CNOT.run (load.emit (copy I)) (additionWord x y w) = additionWord x y (w + inject x) := by
  funext p
  rcases p with i | j | a | b | u
  · exact GatePlacement.run_emit_off_target _ _ _ _ fun _ => Sum.inr_ne_inl
  · exact GatePlacement.run_emit_off_target _ _ _ _ fun _ h => Sum.inr_ne_inl (Sum.inr.inj h)
  · let L := load (I := I) (J := J) (W := W)
    change CNOT.run (L.emit _) _ (L.target a) = w (.inl a) + x a
    rw [GatePlacement.run_emit_target]
    exact congrArg (w (.inl a) + ·) (congrFun (Matching.linear_ofEquiv (Equiv.refl I) x) a)
  · rw [GatePlacement.run_emit_off_target _ _ _ _ (by intro a h; cases h)]
    exact (add_zero _).symm
  · rw [GatePlacement.run_emit_off_target _ _ _ _ (by intro a h; cases h)]
    exact (add_zero _).symm

omit [Fintype I] in
private theorem runRead (x : Bits I) (y : Bits J) (w : Bits (Bank I J W)) :
    CNOT.run (readout.emit (copy J)) (additionWord x y w) = additionWord x (y + pick w) w := by
  funext p
  rcases p with i | j | a
  · exact GatePlacement.run_emit_off_target _ _ _ _ fun _ => Sum.inr_ne_inl
  · let L := readout (I := I) (J := J) (W := W)
    change CNOT.run (L.emit _) _ (L.target j) = y j + pick w j
    rw [GatePlacement.run_emit_target]
    exact congrArg (y j + ·) (congrFun (Matching.linear_ofEquiv (Equiv.refl J) (pick w)) j)
  · exact GatePlacement.run_emit_off_target _ _ _ _ fun _ h => Sum.inl_ne_inr (Sum.inr.inj h)

omit [Fintype I] [Fintype J] in
private theorem runWork (x : Bits I) (y : Bits J) (w : Bits (Bank I J W))
    (A : List (List (CNOT (Bank I J W)))) :
    CNOT.run (CNOT.embedLayers place A).flatten (additionWord x y w) =
      additionWord x y (CNOT.run A.flatten w) := by
  rw [CNOT.flatten_embedLayers]
  funext p
  rcases p with i | j | a
  · apply CNOT.run_embed_off; rintro ⟨b,h⟩; cases h
  · apply CNOT.run_embed_off; rintro ⟨b,h⟩; cases h
  · exact congrFun (CNOT.run_embed place A.flatten (additionWord x y w)) a

variable (A : List (List (CNOT (Bank I J W))))

def pass : List (List (CNOT (Wire I J W))) :=
  CNOT.embedLayers place A ++ [readout.emit (copy J)] ++ CNOT.embedLayers place (CNOT.reverseLayers A)

def circuit : List (List (CNOT (Wire I J W))) :=
  [load.emit (copy I)] ++ pass A ++ [load.emit (copy I)] ++ pass A

omit [Fintype I] in
theorem passRun (x : Bits I) (y : Bits J) (w : Bits (Bank I J W)) :
    CNOT.run (pass A).flatten (additionWord x y w) =
      additionWord x (y + pick (CNOT.run A.flatten w)) w := by
  simp only [pass,List.flatten_append,List.flatten_cons,List.flatten_nil,List.append_nil,
    CNOT.run_append,runWork,runRead,CNOT.flatten_reverseLayers,CNOT.run_reverse_run]

/-- Lemma 9 for physical gates. The work value is universally quantified. -/
theorem run (x : Bits I) (y : Bits J) (w : Bits (Bank I J W)) :
    CNOT.run (circuit A).flatten (additionWord x y w) =
      additionWord x (y + pick (CNOT.run A.flatten (inject x))) w := by
  simp only [circuit,List.flatten_append,List.flatten_cons,List.flatten_nil,List.append_nil,
    CNOT.run_append,runLoad,passRun,add_assoc w,binary_add_self,add_zero]
  rw [← CNOT.linearRun_apply, map_add, CNOT.linearRun_apply, CNOT.linearRun_apply]
  have hp (v u : Bits (Bank I J W)) : pick (v+u) = pick v + pick u := rfl
  rw [hp,add_assoc y,add_right_comm, binary_add_self,zero_add]

omit [DecidableEq W] in
theorem valid (hv : CNOT.ValidLayers A) : CNOT.ValidLayers (circuit A) := by
  have hc {K : Type} [DecidableEq K] [Fintype K] (P : GatePlacement K K (Wire I J W)) :
      (P.emit (copy K)).Pairwise CNOT.Disjoint :=
    List.Pairwise.imp_of_mem (fun hs ht hne => GatePlacement.emitted_gates_disjoint _ _ hs ht hne)
        (GatePlacement.emit_nodup _ _)
  have hp : CNOT.ValidLayers (pass A) := by
    intro layer h
    simp only [pass,List.mem_append,List.mem_singleton] at h
    rcases h with (ha | rfl) | hb
    · exact CNOT.embedLayers_valid _ hv _ ha
    · exact hc _
    · exact CNOT.embedLayers_valid _ (CNOT.reverseLayers_valid hv) _ hb
  intro layer h
  simp only [circuit,List.mem_append,List.mem_singleton] at h
  rcases h with ((rfl | ha) | rfl) | hb
  · exact hc _
  · exact hp _ ha
  · exact hc _
  · exact hp _ hb

omit [DecidableEq W] in
theorem resources :
    (circuit A).flatten.length = 4 * A.flatten.length + 2 * Fintype.card I + 2 * Fintype.card J ∧
    (circuit A).length = 4 * A.length + 4 := by
  constructor
  · simp only [circuit,pass,List.flatten_append,List.flatten_cons,List.flatten_nil,List.append_nil,
      List.length_append, CNOT.embedLayers_gateCount,CNOT.flatten_reverseLayers,List.length_reverse,
      GatePlacement.length_emit,copy]
    simp
    omega
  · simp [circuit, pass, CNOT.reverseLayers]
    omega

/-- An arbitrary clean adder becomes an adder with occupied work bits. -/
theorem fromClean {T : Bits I →ₗ[Bit] Bits J} (D : CleanAddition T W)
    (x : Bits I) (y : Bits J) (w : Bits (Bank I J W)) :
    CNOT.run (circuit D.layers).flatten (additionWord x y w) =
      additionWord x (y + T x) w := by
  rw [run,inject,D.run,zero_add]
  rfl

section Transposition
open QEC.Coding
variable [Fintype W] {T : Bits I →ₗ[Bit] Bits J} (D : CleanAddition T W)

def exchange : Bank I J W ≃ Bank J I W :=
  (Equiv.sumAssoc I J W).symm.trans (((Equiv.sumComm I J).sumCongr
    (Equiv.refl W)).trans (Equiv.sumAssoc J I W))

def backwards := CNOT.embedLayers exchange.toEmbedding (CNOT.transposeLayers D.layers)

/-- Appendix E.4. Inject on the old output coordinates. Only the old
input coordinates are read, since the other coordinates may contain garbage. -/
theorem readTranspose (y : Bits J) :
    pick (CNOT.run (backwards D).flatten (inject y)) = transpose T y := by
  let e := exchange (I := I) (J := J) (W := W)
  have ha := CNOT.run_embed e.toEmbedding (CNOT.transposeLayers D.layers).flatten (inject y)
  have he : inject y ∘ e.toEmbedding = additionWord (0 : Bits I) y (0 : Bits W) := by
    funext p
    rcases p with i | j | w <;> rfl
  rw [he, ← CNOT.linearRun_apply (CNOT.transposeLayers D.layers).flatten,
    ← CNOT.transpose_linearRun_layers] at ha
  apply sub_eq_zero.mp
  apply dotProduct_eq_zero_iff.mp
  intro x
  rw [sub_dotProduct, sub_eq_zero]
  let v := additionWord (0 : Bits I) y (0 : Bits W)
  calc
    _ = wordPairing (transpose (CNOT.linearRun D.layers.flatten) v)
        (additionWord x (0 : Bits J) (0 : Bits W)) := by
      unfold backwards
      rw [CNOT.flatten_embedLayers]
      change _ = wordPairing (transpose (CNOT.linearRun D.layers.flatten)
        (additionWord (0 : Bits I) y (0 : Bits W))) _
      rw [← ha]
      simp [wordPairing_apply,dotProduct,AdditionWires,Bank,additionWord,pick,Function.comp_def]
      rfl
    _ = _ := by
      change _ = wordPairing (transpose T y) x
      rw [wordPairing_wordLinearMapTranspose,CNOT.linearRun_apply,D.run,
        wordPairing_wordLinearMapTranspose]
      simp [v,wordPairing_apply,dotProduct,AdditionWires,additionWord]

theorem cleanTranspose :
    ∃ B : CleanAddition (transpose T) (Bank J I W),
      B.layers.flatten.length = 4 * D.layers.flatten.length + 2 * Fintype.card J + 2 * Fintype.card I ∧
      B.layers.length = 4 * D.layers.length + 4 := by
  have hv := CNOT.embedLayers_valid (exchange (I := I) (J := J) (W := W)).toEmbedding
    (CNOT.transposeLayers_valid D.valid)
  refine ⟨⟨circuit (backwards D), valid _ hv, ?_⟩, ?_⟩
  · intro x y
    rw [run,readTranspose]
  · simpa only [backwards,CNOT.embedLayers_gateCount,CNOT.embedLayers_depth,
      CNOT.transposeLayers_gateCount,CNOT.transposeLayers_depth] using resources (backwards D)
end Transposition

section Power
variable {T : Module.End Bit (Bits I)} (D : CleanAddition T W)

abbrev flipBank : Equiv.Perm (Bank I I W) := exchange

def twoRounds := CNOT.embedLayers flipBank.toEmbedding D.layers ++ D.layers

omit [Fintype I] in
theorem twoRun (x y : Bits I) :
    CNOT.run (twoRounds D).flatten (additionWord x y 0) =
      additionWord (x + T y) (y + T (x + T y)) 0 := by
  rw [twoRounds,List.flatten_append,CNOT.run_append,CNOT.flatten_embedLayers]
  have hw : CNOT.run (D.layers.flatten.map (CNOT.embed flipBank.toEmbedding)) (additionWord x y 0) =
      additionWord (x + T y) y 0 := by
    let e := flipBank (I := I) (W := W)
    have h := CNOT.run_embed e.toEmbedding D.layers.flatten (additionWord x y 0)
    have he : additionWord x y (0 : Bits W) ∘ e.toEmbedding = additionWord y x 0 := by
      funext v
      rcases v with i | j | w <;> rfl
    rw [he,D.run] at h
    funext v
    rcases v with i | j | w
    · exact congrFun h (.inr (.inl i))
    · exact congrFun h (.inl j)
    · exact congrFun h (.inr (.inr w))
  rw [hw,D.run]

def rounds : ℕ → List (List (CNOT (Bank I I W)))
  | 0 => []
  | n+1 => rounds n ++ twoRounds D

omit [Fintype I] in
theorem roundRun (n : ℕ) (x y : Bits I) :
    CNOT.run (rounds D n).flatten (additionWord x y 0) =
      let p := ((bankRound T).toLinearMap ^ (2*n)) (x,y)
      additionWord p.1 p.2 0 := by
  induction n with
  | zero => simp [rounds]; rfl
  | succ n ih =>
    rw [rounds,List.flatten_append,CNOT.run_append,ih,Nat.mul_succ,Nat.add_comm (2*n),
      pow_add,Module.End.mul_apply,twoRun]
    rfl

omit [Fintype I] in
theorem roundResources (n : ℕ) :
    CNOT.ValidLayers (rounds D n) ∧
    (rounds D n).flatten.length = 2*n*D.layers.flatten.length ∧
    (rounds D n).length = 2*n*D.layers.length := by
  induction n with
  | zero => simp [rounds,CNOT.ValidLayers]
  | succ n ih =>
    rw [rounds,twoRounds]
    refine ⟨?_,?_,?_⟩
    · intro l hl
      rcases List.mem_append.mp hl with h | h
      · exact ih.1 l h
      rcases List.mem_append.mp h with h | h
      · exact CNOT.embedLayers_valid _ D.valid l h
      · exact D.valid l h
    · simp only [List.flatten_append,List.length_append,CNOT.embedLayers_gateCount,ih.2.1]
      ring
    · simp only [List.length_append,CNOT.embedLayers_depth,ih.2.2]
      ring

/-- Powering a clean adder by the dyadic recurrence, with two additional
banks. The layers restore all extra storage even when it is occupied. -/
theorem dyadic (k : ℕ) :
    ∃ B : CleanAddition (T ^ (2 ^ (k+1) - 1 : ℕ)) (Bank I I W),
      B.layers.flatten.length = 4 * (2 ^ (k+1) * D.layers.flatten.length) + 4 * Fintype.card I ∧
      B.layers.length = 4 * (2 ^ (k+1) * D.layers.length) + 4 ∧
      ∀ x y w, CNOT.run B.layers.flatten (additionWord x y w) =
        additionWord x (y + (T ^ (2 ^ (k+1) - 1 : ℕ)) x) w := by
  let F := rounds D (2^k)
  have hv := roundResources D (2^k)
  have hr (x y : Bits I) (w : Bits (Bank I I W)) :
      CNOT.run (circuit F).flatten (additionWord x y w) =
        additionWord x (y + (T ^ (2 ^ (k+1) - 1 : ℕ)) x) w := by
    rw [run,inject,show F = rounds D (2^k) from rfl,roundRun,← pow_succ']
    change additionWord x (y + (((bankRound T).toLinearMap ^ (2 ^ (k+1) : ℕ)) (x,0)).2) w = _
    rw [dyadic_readout]
  refine ⟨⟨circuit F, valid F hv.1, fun x y => hr x y 0⟩,?_,?_,hr⟩
  · change (circuit F).flatten.length = _
    rw [(resources F).1, show F = rounds D (2^k) from rfl, hv.2.1, pow_succ' 2 k]
    ring
  · change (circuit F).length = _
    rw [(resources F).2, show F = rounds D (2^k) from rfl, hv.2.2, pow_succ' 2 k]

end Power
end
end QLDPCEncoding.BorrowedReadout
