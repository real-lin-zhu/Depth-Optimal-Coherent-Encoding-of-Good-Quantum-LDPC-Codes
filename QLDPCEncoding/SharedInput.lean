import QLDPCEncoding.Shared

namespace QLDPCEncoding.Shared
noncomputable section
variable {I J K W V S : Type} [DecidableEq I] [DecidableEq J]
  [DecidableEq W] [DecidableEq V] [DecidableEq S]
  {T : Bits I →ₗ[Bit] Bits J} {U : Bits J →ₗ[Bit] Bits K}

def leftLift {A : Type} [DecidableEq A] (P : TableProgram A) : TableStep A S where
  program := P.place ⟨Sum.inl,Sum.inl_injective⟩
  effect := P.run
  restore v := by
    let e : A ↪ A ⊕ S := ⟨Sum.inl,Sum.inl_injective⟩
    funext a
    cases a with
    | inl x => exact congrFun (TableProgram.placeRun e P (Sum.elim v 0)) x
    | inr s =>
      apply TableProgram.placeOff
      rintro ⟨i,h⟩; cases h

/-- Lift a scratch-restoring computation to a larger persistent bank. -/
def transport {A M : Type} [DecidableEq A] [DecidableEq M]
    (p : TableStep A S) (e : A ↪ M) : TableStep M S where
  program := p.program.place (Function.Embedding.sumMap e (Function.Embedding.refl S))
  effect v := fun m => (p.program.place
    (Function.Embedding.sumMap e (Function.Embedding.refl S))).run (Sum.elim v 0) (.inl m)
  restore v := by
    let f := Function.Embedding.sumMap e (Function.Embedding.refl S)
    have h : Sum.elim v (0 : Bits S) ∘ f = Sum.elim (v ∘ e) (0 : Bits S) := by
      funext a; cases a <;> rfl
    have he := TableProgram.placeRun f p.program (Sum.elim v 0)
    rw [h,p.restore] at he
    funext a
    cases a with
    | inl m => rfl
    | inr s => exact congrFun he (.inr s)

theorem transportRun {A M : Type} [DecidableEq A] [DecidableEq M]
    (p : TableStep A S) (e : A ↪ M) (v : Bits M) :
    (transport p e).effect v ∘ e = p.effect (v ∘ e) := by
  let f := Function.Embedding.sumMap e (Function.Embedding.refl S)
  have h : Sum.elim v (0 : Bits S) ∘ f = Sum.elim (v ∘ e) (0 : Bits S) := by
    funext a; cases a <;> rfl
  have he := TableProgram.placeRun f p.program (Sum.elim v 0)
  rw [h,p.restore] at he
  exact funext fun a => congrFun he (.inl a)

def prepend (P : Forward T W) (Q : Shared U V S) : Shared (U.comp T) (W ⊕ V) S where
  step := TableStep.chain [leftLift (P.prog.place Forward.first),
    transport Q.step (Forward.next P.output)]
  output := Q.output.trans (Forward.next P.output)
  correct x := by
    let v := Sum.elim x (0 : Bits (W ⊕ V))
    have hx : v ∘ Forward.first = Sum.elim x (0 : Bits W) := by
      funext a; cases a <;> rfl
    have h : (P.prog.place Forward.first).run v ∘ Forward.next P.output =
        Sum.elim (T x) (0 : Bits V) := by
      funext a
      cases a with
      | inl j =>
        have he := TableProgram.placeRun Forward.first P.prog v
        rw [hx] at he
        exact (congrFun he (P.output j)).trans (congrFun (P.correct x) j)
      | inr w =>
        apply TableProgram.placeOff
        rintro ⟨i|u,hi⟩ <;> cases hi
    have he := transportRun Q.step (Forward.next P.output) ((P.prog.place Forward.first).run v)
    rw [h] at he
    exact funext fun k => (congrFun he (Q.output k)).trans (congrFun (Q.correct (T x)) k)

theorem prependCost (P : Forward T W) (Q : Shared U V S) :
    (prepend P Q).step.program.gates = P.prog.gates + Q.step.program.gates ∧
    (prepend P Q).step.program.depth = P.prog.depth + Q.step.program.depth := by
  have h := TableStep.chainCost [leftLift (P.prog.place Forward.first),
    transport Q.step (Forward.next P.output)]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero,
    leftLift,transport,TableProgram.placeDepth,TableProgram.placeGates] at h
  exact h

end
end QLDPCEncoding.Shared
