import QLDPCEncoding.PublishOrdered
import QLDPCEncoding.LayerBlock
import QLDPCEncoding.SharedInput

namespace QLDPCEncoding

def KeepsBlocks {W V : Type} (a : List (List (CNOT W))) (b : List (List (CNOT V)))
    (offset : ℕ) : Prop :=
  ∀ {X : Type} {rs : List (List (X × X))} {n : ℕ},
    LayerBlock rs n a → LayerBlock rs (offset+n) b

namespace KeepsBlocks
variable {W V U : Type} {a : List (List (CNOT W))} {b : List (List (CNOT V))}
  {c : List (List (CNOT U))} {p q : ℕ}

theorem trans (h : KeepsBlocks a b p) (g : KeepsBlocks b c q) : KeepsBlocks a c (q+p) := by
  intro X rs n r
  rw [Nat.add_assoc]
  exact g (h r)

theorem place (e : W ↪ V) (ls : List (List (CNOT W))) :
    KeepsBlocks ls (CNOT.embedLayers e ls) 0 := by
  intro X rs n h
  rw [Nat.zero_add]
  exact h.embed e

theorem middle {Y : Type} (e : W ↪ V) (f : Y ↪ V) (xs : List (List (CNOT Y)))
    (ys : List (List (CNOT W))) :
    KeepsBlocks ys (CNOT.embedLayers f xs ++ CNOT.embedLayers e ys ++
      CNOT.embedLayers f xs) xs.length := by
  intro X rs n h
  simpa only [CNOT.embedLayers_depth] using
    (((h.embed e).prepend (CNOT.embedLayers f xs)).append (CNOT.embedLayers f xs))

theorem compose {I J K U : Type} [DecidableEq I] [DecidableEq J] [DecidableEq K]
    [DecidableEq W] [DecidableEq U] {T : Bits I →ₗ[Bit] Bits J} {S : Bits J →ₗ[Bit] Bits K}
    (A : CleanAddition T U) (B : CleanAddition S W) :
    KeepsBlocks B.layers (A.compose B).layers A.layers.length := by
  unfold CleanAddition.compose
  exact middle _ _ _ _

end KeepsBlocks

namespace Shared
noncomputable section
variable {I J K W V S : Type} [DecidableEq I] [DecidableEq J] [DecidableEq K]
  [DecidableEq W] [DecidableEq V] [DecidableEq S]
  {T : Bits I →ₗ[Bit] Bits J} {U : Bits J →ₗ[Bit] Bits K}

theorem extend_blocks (P : Shared T W S) (A : CleanAddition U S) :
    KeepsBlocks P.step.program.layers (P.extend A).step.program.layers 0 := by
  intro X rs n h
  rw [Nat.zero_add]
  let e := Function.Embedding.sumMap (Forward.first (I := I) (W := W) (V := K))
    (Function.Embedding.refl S)
  exact (h.embed e).append
    ((TableStep.reserve (Forward.next P.output) (Function.Embedding.refl S) A).program.layers ++ [])

omit [DecidableEq K] in
theorem prepend_blocks (P : Forward T W) (Q : Shared U V S) :
    KeepsBlocks Q.step.program.layers (prepend P Q).step.program.layers P.prog.depth := by
  intro X rs n h
  let e := Function.Embedding.sumMap (Forward.next (V := V) P.output) (Function.Embedding.refl S)
  let R := leftLift (S := S) (P.prog.place (Forward.first (V := V)))
  have he : R.program.layers.length = P.prog.depth := by
    unfold R
    simp only [leftLift,TableProgram.place,TableProgram.depth,CNOT.embedLayers_depth]
  rw [← he]
  exact ((h.embed e).append []).prepend R.program.layers

omit [DecidableEq K] in
def readout (ls : List (List (CNOT ((I ⊕ W) ⊕ S)))) (output : J ↪ I ⊕ W) :
    Pass I J (W ⊕ S) :=
  let e := (Equiv.sumAssoc I W S).toEmbedding
  let input : I ⊕ W ↪ (I ⊕ W) ⊕ S := ⟨Sum.inl,Sum.inl_injective⟩
  ⟨CNOT.embedLayers e ls,output.trans (input.trans e)⟩

theorem publish_blocks [Fintype J] (P : Shared T W S) (o : VisitOrder J) :
    ∃ A : CleanAddition T (W ⊕ S),
      A.layers.flatten.length = 2*P.step.program.gates + Fintype.card J ∧
      A.layers.length = 2*P.step.program.depth + 1 ∧
      KeepsBlocks P.step.program.layers A.layers 0 ∧
      A.layers = (readout P.step.program.layers P.output).publish o := by
  let e := (Equiv.sumAssoc I W S).toEmbedding
  let input : I ⊕ W ↪ (I ⊕ W) ⊕ S := ⟨Sum.inl,Sum.inl_injective⟩
  let out := P.output.trans (input.trans e)
  let R := P.step.program.place e
  have read (x : Bits I) : R.run (Sum.elim x 0) ∘ out = T x := by
    have hw : Sum.elim x (0 : Bits (W ⊕ S)) ∘ e =
        Sum.elim (Sum.elim x 0) (0 : Bits S) := by
      funext t
      rcases t with (i|m)|s <;> rfl
    have he := TableProgram.placeRun e P.step.program (Sum.elim x 0)
    rw [hw,P.step.restore] at he
    exact (congrArg (fun f => f ∘ (P.output.trans input)) he).trans (P.correct x)
  let F : Forward T (W ⊕ S) := ⟨R,out,read⟩
  obtain ⟨A,g,d,ha⟩ := F.publishOrdered o
  refine ⟨A,?_,?_,?_,ha⟩
  · exact g.trans (by rw [show F.prog = R from rfl,show R = P.step.program.place e from rfl,
      TableProgram.placeGates])
  · exact d.trans (by rw [show F.prog = R from rfl,show R = P.step.program.place e from rfl,
      TableProgram.placeDepth])
  · intro X rs n h
    rw [zero_add,ha]
    exact (((h.embed e).embed (TableProgram.bank (J := J))).append
      [AdditiveFFT.localCopy (TableProgram.put out) o.items]).append
      (R.undo.place TableProgram.bank).layers

end
end Shared
end QLDPCEncoding
