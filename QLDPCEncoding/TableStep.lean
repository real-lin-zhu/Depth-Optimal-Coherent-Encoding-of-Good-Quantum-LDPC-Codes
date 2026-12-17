import QLDPCEncoding.TableProgram

/-! Reserved boundary tables and a common pool of temporary wires.
Each batch has its own boundary sizes and may use a different subset
of the same pool of wires. -/

namespace QLDPCEncoding
noncomputable section

structure TableStep (M S : Type) [DecidableEq M] [DecidableEq S] where
  program : TableProgram (M ⊕ S)
  effect : Bits M → Bits M
  restore : ∀ x, program.run (Sum.elim x 0) = Sum.elim (effect x) 0

namespace TableStep
open scoped Classical

variable {M S I J W : Type} [DecidableEq M] [DecidableEq S]
  [DecidableEq I] [DecidableEq J] [DecidableEq W]

def layout (e : I ⊕ J ↪ M) (u : W ↪ S) : AdditionWires I J W ↪ M ⊕ S where
  toFun := Sum.elim (fun i => .inl (e (.inl i)))
    (Sum.elim (fun j => .inl (e (.inr j))) (fun w => .inr (u w)))
  inj' := by
    rintro (i|j|w) (k|l|v) h <;>
      simp [e.injective.eq_iff,u.injective.eq_iff] at h <;> simp [h]

def write (e : I ⊕ J ↪ M) (T : Bits I →ₗ[Bit] Bits J) (x : Bits M) (m : M) : Bit :=
  if h : ∃ j, e (.inr j) = m then x m + T (fun i => x (e (.inl i))) h.choose
  else x m

omit [DecidableEq M] [DecidableEq I] [DecidableEq J] in
theorem writeAt (e : I ⊕ J ↪ M) (T : Bits I →ₗ[Bit] Bits J) (x : Bits M) (j : J) :
    write e T x (e (.inr j)) = x (e (.inr j)) + T (fun i => x (e (.inl i))) j := by
  have h : ∃ k, e (.inr k) = e (.inr j) := ⟨j,rfl⟩
  rw [write,dif_pos h,Sum.inr.inj (e.injective h.choose_spec)]

omit [DecidableEq M] [DecidableEq I] [DecidableEq J] in
theorem writeOff (e : I ⊕ J ↪ M) (T : Bits I →ₗ[Bit] Bits J) (x : Bits M)
    (m : M) (h : ∀ j, e (.inr j) ≠ m) : write e T x m = x m :=
  dif_neg (by rintro ⟨j,hj⟩; exact h j hj)

def reserve (e : I ⊕ J ↪ M) (u : W ↪ S) {T : Bits I →ₗ[Bit] Bits J}
    (A : CleanAddition T W) : TableStep M S where
  program := (TableProgram.stage A).place (layout e u)
  effect := write e T
  restore x := by
    let v := Sum.elim x (0 : Bits S)
    let a := fun i => x (e (.inl i))
    let b := fun j => x (e (.inr j))
    have h : v ∘ layout e u = additionWord a b 0 := by
      funext p; rcases p with i|j|w <;> rfl
    obtain ⟨hr,ho⟩ := TableProgram.stageRun A (layout e u) v a b h
    funext t
    cases t with
    | inl m =>
      by_cases hm : m ∈ Set.range e
      · obtain ⟨i|j,rfl⟩ := hm
        · rw [Sum.elim_inl,writeOff _ _ _ _ (fun j h => Sum.inr_ne_inl (e.injective h))]
          exact congrFun hr (.inl i)
        · rw [Sum.elim_inl,writeAt]
          exact congrFun hr (.inr (.inl j))
      · have hout : Sum.inl m ∉ Set.range (layout e u) := by
          rintro ⟨i|j|w,hp⟩
          · exact hm ⟨.inl i,Sum.inl.inj hp⟩
          · exact hm ⟨.inr j,Sum.inl.inj hp⟩
          · cases hp
        rw [Sum.elim_inl,writeOff _ _ _ _ (fun j hj => hm ⟨.inr j,hj⟩)]
        exact ho _ hout
    | inr s =>
      by_cases hs : s ∈ Set.range u
      · obtain ⟨w,rfl⟩ := hs
        exact congrFun hr (.inr (.inr w))
      · apply ho
        rintro ⟨i|j|w,hp⟩
        · cases hp
        · cases hp
        · exact hs ⟨w,Sum.inr.inj hp⟩

theorem reserveCost (e : I ⊕ J ↪ M) (u : W ↪ S) {T : Bits I →ₗ[Bit] Bits J}
    (A : CleanAddition T W) :
    (reserve e u A).program.gates = A.layers.flatten.length ∧
    (reserve e u A).program.depth = A.layers.length :=
  ⟨TableProgram.placeGates _ _,TableProgram.placeDepth _ _⟩

/-- One bottom-up interval batch. Its only persistent change is the
addition to the reserved output. The scratch embedding can be chosen
afresh for each batch, independently of all the other embeddings. -/
theorem batch [Fintype J] [Fintype W] [Fintype S]
    (e : I ⊕ J ↪ M) (fit : Fintype.card W ≤ Fintype.card S)
    (ps : List (TableProgram (I ⊕ W))) (root : J ↪ I ⊕ W)
    (T : Bits I →ₗ[Bit] Bits J)
    (h : ∀ x, (ps.foldl (fun t p => p.run t) (Sum.elim x (0 : Bits W))) ∘ root = T x) :
    ∃ B : TableStep M S, B.effect = write e T ∧
      B.program.gates = 2 * (ps.map TableProgram.gates).sum + Fintype.card J ∧
      B.program.depth = 2 * (ps.map TableProgram.depth).sum + 1 := by
  obtain ⟨u⟩ := Function.Embedding.nonempty_of_card_le fit
  obtain ⟨A,g,d⟩ := (TableProgram.schedule ps).clean root T (by
    intro x
    rw [TableProgram.scheduleRun]
    exact h x)
  refine ⟨reserve e u A,rfl,?_⟩
  obtain ⟨hg,hd⟩ := reserveCost e u A
  obtain ⟨cg,cd⟩ := TableProgram.scheduleCost ps
  rw [hg,hd,g,d,cg,cd]
  exact ⟨rfl,rfl⟩

def chain (ps : List (TableStep M S)) : TableStep M S where
  program := TableProgram.schedule (ps.map TableStep.program)
  effect x := ps.foldl (fun v p => p.effect v) x
  restore x := by
    rw [TableProgram.scheduleRun]
    induction ps generalizing x with
    | nil => rfl
    | cons p ps ih => simp only [List.map_cons,List.foldl_cons,p.restore,ih]

theorem chainCost (ps : List (TableStep M S)) :
    (chain ps).program.gates = (ps.map fun p => p.program.gates).sum ∧
    (chain ps).program.depth = (ps.map fun p => p.program.depth).sum := by
  simpa only [chain,List.map_map,Function.comp_def] using
    TableProgram.scheduleCost (ps.map TableStep.program)

/-- Add the final reserved roots to the external target and reverse
all batches. No per-interval reversal is nested inside an earlier one. -/
theorem finish [Fintype J] (ps : List (TableStep (I ⊕ M) S))
    (root : J ↪ I ⊕ M) (T : Bits I →ₗ[Bit] Bits J)
    (h : ∀ x, (ps.foldl (fun v p => p.effect v) (Sum.elim x (0 : Bits M))) ∘ root = T x) :
    ∃ A : CleanAddition T (M ⊕ S),
      A.layers.flatten.length = 2 * (ps.map fun p => p.program.gates).sum + Fintype.card J ∧
      A.layers.length = 2 * (ps.map fun p => p.program.depth).sum + 1 := by
  let e := (Equiv.sumAssoc I M S).toEmbedding
  let input : I ⊕ M ↪ (I ⊕ M) ⊕ S := ⟨Sum.inl,Sum.inl_injective⟩
  let P := (chain ps).program
  have read (x : Bits I) :
      (P.place e).run (Sum.elim x 0) ∘ (root.trans (input.trans e)) = T x := by
    have hw : Sum.elim x (0 : Bits (M ⊕ S)) ∘ e =
        Sum.elim (Sum.elim x 0) (0 : Bits S) := by
      funext t
      rcases t with (i|m)|s <;> rfl
    have he := TableProgram.placeRun e P (Sum.elim x 0)
    rw [hw,show P = (chain ps).program from rfl,(chain ps).restore] at he
    exact (congrArg (fun f => f ∘ (root.trans input)) he).trans (h x)
  obtain ⟨A,g,d⟩ := (P.place e).clean _ T read
  obtain ⟨cg,cd⟩ := chainCost ps
  refine ⟨A,?_⟩
  simp only [g,d,TableProgram.placeGates,TableProgram.placeDepth,P,cg,cd,and_self]

/-- The transpose is another clean adder, even though intermediate
tables only need to be correct for zero scratch inputs. -/
theorem both [Fintype I] [Fintype J] [Fintype M] [Fintype S]
    (ps : List (TableStep (I ⊕ M) S))
    (root : J ↪ I ⊕ M) (T : Bits I →ₗ[Bit] Bits J)
    (h : ∀ x, (ps.foldl (fun v p => p.effect v) (Sum.elim x (0 : Bits M))) ∘ root = T x) :
    let g := (ps.map fun p => p.program.gates).sum
    let d := (ps.map fun p => p.program.depth).sum
    ∃ (A : CleanAddition T (M ⊕ S))
      (B : CleanAddition (transpose T) (BorrowedReadout.Bank J I (M ⊕ S))),
      A.layers.flatten.length = 2*g + Fintype.card J ∧
      A.layers.length = 2*d + 1 ∧
      B.layers.flatten.length = 8*g + 6*Fintype.card J + 2*Fintype.card I ∧
      B.layers.length = 8*d + 8 := by
  intro g d
  obtain ⟨A,ga,da⟩ := finish ps root T h
  obtain ⟨B,gb,db⟩ := BorrowedReadout.cleanTranspose A
  refine ⟨A,B,ga,da,?_,?_⟩
  · rw [gb,ga]; unfold g; ring
  · rw [db,da]; unfold d; ring

end TableStep
end
end QLDPCEncoding
