import QLDPCEncoding.Forward
import QLDPCEncoding.TableStep

namespace QLDPCEncoding
noncomputable section

/-- Persistent wires W can retain data. The same S is available again
after every interval, without reversing the preceding intervals. -/
structure Shared {I J : Type} [DecidableEq I] (T : Bits I →ₗ[Bit] Bits J)
    (W S : Type) [DecidableEq W] [DecidableEq S] where
  step : TableStep (I ⊕ W) S
  output : J ↪ I ⊕ W
  correct : ∀ x, step.effect (Sum.elim x 0) ∘ output = T x

namespace Shared
variable {I J K W S : Type} [DecidableEq I] [DecidableEq J] [DecidableEq K]
  [DecidableEq W] [DecidableEq S] {T : Bits I →ₗ[Bit] Bits J}
  {U : Bits J →ₗ[Bit] Bits K}

def single (A : CleanAddition T S) : Shared T J S where
  step := TableStep.reserve (Function.Embedding.refl _) (Function.Embedding.refl _) A
  output := ⟨Sum.inr,Sum.inr_injective⟩
  correct x := by
    funext j
    exact (TableStep.writeAt (Function.Embedding.refl _) T (Sum.elim x 0) j).trans
      (zero_add _)

def expand (p : TableStep (I ⊕ W) S) : TableStep (I ⊕ W ⊕ K) S where
  program := p.program.place (Function.Embedding.sumMap Forward.first (Function.Embedding.refl _))
  effect v := Sum.elim (fun i => p.effect (v ∘ Forward.first) (.inl i))
    (Sum.elim (fun w => p.effect (v ∘ Forward.first) (.inr w)) (fun k => v (.inr (.inr k))))
  restore v := by
    let e := Function.Embedding.sumMap (Forward.first (I := I) (W := W) (V := K))
      (Function.Embedding.refl S)
    let x := Sum.elim v (0 : Bits S)
    have hv : x ∘ e = Sum.elim (v ∘ Forward.first) (0 : Bits S) := by
      funext a; cases a <;> rfl
    have h := TableProgram.placeRun e p.program x
    rw [hv,p.restore] at h
    funext a
    rcases a with (i|w|k)|s
    · exact congrFun h (.inl (.inl i))
    · exact congrFun h (.inl (.inr w))
    · apply TableProgram.placeOff
      rintro ⟨(i|u)|s,he⟩ <;> cases he
    · exact congrFun h (.inr s)

def extend (P : Shared T W S) (A : CleanAddition U S) : Shared (U.comp T) (W ⊕ K) S where
  step := TableStep.chain [expand P.step,
    TableStep.reserve (Forward.next P.output) (Function.Embedding.refl _) A]
  output := ⟨fun k => .inr (.inr k),by intro i j h; simpa using h⟩
  correct x := by
    let v := Sum.elim x (0 : Bits (W ⊕ K))
    let y := (expand (K := K) P.step).effect v
    have hy : (fun j => y (Forward.next P.output (.inl j))) = T x := by
      have hv : v ∘ Forward.first = Sum.elim x (0 : Bits W) := by
        funext a; cases a <;> rfl
      rw [← P.correct x,← hv]
      funext j
      change y (Forward.first (P.output j)) = P.step.effect (v ∘ Forward.first) (P.output j)
      cases P.output j <;> rfl
    funext k
    have h := TableStep.writeAt (Forward.next P.output) U y k
    rw [hy] at h
    exact h.trans (zero_add _)

theorem extendCost (P : Shared T W S) (A : CleanAddition U S) :
    (P.extend A).step.program.gates = P.step.program.gates + A.layers.flatten.length ∧
    (P.extend A).step.program.depth = P.step.program.depth + A.layers.length := by
  have h := TableStep.chainCost [expand (K := K) P.step,
    TableStep.reserve (Forward.next P.output) (Function.Embedding.refl _) A]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero,
    expand,TableStep.reserve,TableProgram.placeDepth,TableProgram.placeGates] at h
  exact h

theorem publish [Fintype J] (P : Shared T W S) :
    ∃ A : CleanAddition T (W ⊕ S),
      A.layers.flatten.length = 2*P.step.program.gates + Fintype.card J ∧
      A.layers.length = 2*P.step.program.depth + 1 := by
  obtain ⟨A,g,d⟩ := TableStep.finish [P.step] P.output T P.correct
  exact ⟨A,by simpa using g,by simpa using d⟩

end Shared
end
end QLDPCEncoding
