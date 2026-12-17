import QLDPCEncoding.TerminalImage

namespace QLDPCEncoding.AdditiveFFT
open EvalTree
noncomputable section

theorem Frontier.image {A B S : Type} [DecidableEq A] [DecidableEq S]
    {U : Bits A →ₗ[Bit] Bits B} (f : Frontier U) (w : Bank)
    (P : Shared (familyValue f.task) w.index.carrier S) :
    ∃ Q : Shared U w.index.carrier S, Q.step.program.gates = P.step.program.gates ∧
      Q.step.program.depth = P.step.program.depth ∧
      (StepImage.ofShared w P).relabel f.src f.dst = StepImage.ofShared w Q ∧
      KeepsBlocks P.step.program.layers Q.step.program.layers 0 := by
  let e := Function.Embedding.sumMap f.src.toEmbedding (Function.Embedding.refl w.index.carrier)
  refine ⟨⟨Shared.transport P.step e,(f.dst.symm.toEmbedding.trans P.output).trans e,?_⟩,
    TableProgram.placeGates _ _,TableProgram.placeDepth _ _,rfl,
    KeepsBlocks.place (Function.Embedding.sumMap e (Function.Embedding.refl S)) _⟩
  intro x
  have hx : Sum.elim x (0 : Bits w.index.carrier) ∘ e =
      Sum.elim (x ∘ f.src) (0 : Bits w.index.carrier) := by
    funext a
    cases a <;> rfl
  have h := Shared.transportRun P.step e (Sum.elim x 0)
  rw [hx] at h
  funext y
  have g := P.correct (x ∘ f.src)
  rw [← f.correct] at g
  exact (congrFun h (P.output (f.dst.symm y))).trans ((congrFun g (f.dst.symm y)).trans
    (congrArg (U x) (f.dst.apply_symm_apply y)))

variable {m L B q : ℕ} {D : ℝ} {K : Type} [Fintype K] [DecidableEq K]
  {t : K → Task} (trees : ∀ i, EvalTree m L D (t i) B)
  (o : VisitOrder K) (W : ∀ i, CompiledTree (t i))
  (P : Forward (forestDown trees) (Σ i, (W i).preBank.index.carrier))
  (A : CleanAddition (batchMap trees) (Fin (3*q)))

def checkedLevel : LevelCode t q :=
  ⟨Bank.family o (fun i => (W i).preBank),
    ⟨Σ i, (trees i).boundary.src.carrier,P.image⟩,
    (nextFamily trees).code (nextOrder trees o),⟨Sources trees,A.layers⟩⟩

theorem attach_spec (w : Bank)
    (p : Shared (familyValue (nextFamily trees).task) w.index.carrier (Fin (3*q))) :
    ∃ (v : Bank) (Q : Shared (familyValue t) v.index.carrier (Fin (3*q))),
      (checkedLevel trees o W P A).attach o ⟨rfl,rfl⟩ (StepImage.ofShared w p) =
        StepImage.ofShared v Q ∧
      Fintype.card v.index.carrier = Fintype.card (Σ i, (W i).preBank.index.carrier) +
        Fintype.card w.index.carrier + volume t ∧
      Q.step.program.gates = P.prog.gates + p.step.program.gates + A.layers.flatten.length ∧
      Q.step.program.depth = P.prog.depth + p.step.program.depth + A.layers.length ∧
      KeepsBlocks p.step.program.layers Q.step.program.layers P.prog.depth := by
  obtain ⟨R,g,d,h,keep⟩ := (nextFamily trees).image w p
  let v := ((Bank.family o (fun i => (W i).preBank)).append w).append
    (Bank.family o (fun i => (t i).outputs))
  have he := (Shared.prepend P R).extendCost A
  obtain ⟨hg,hd⟩ := Shared.prependCost P R
  rw [hg,hd,g,d] at he
  rw [← forestCorrect trees]
  refine ⟨v,(Shared.prepend P R).extend A,?_,?_,he.1,he.2,?_⟩
  · change (StepImage.prepend (Bank.family o fun i => (W i).preBank) P.image
      ((StepImage.ofShared w p).relabel (nextFamily trees).src (nextFamily trees).dst)).extend
        (Bank.family o (fun i => (t i).outputs)) A.layers = _
    rw [h]
    rfl
  · change Fintype.card (((Σ i, (W i).preBank.index.carrier) ⊕ w.index.carrier) ⊕ FamilyOut t) = _
    simp only [Fintype.card_sum,Fintype.card_sigma,Task.outputSize,volume]
  · intro X rs n hblock
    have hkeep := (Shared.prepend P R).extend_blocks A (Shared.prepend_blocks P R (keep hblock))
    simp only [zero_add] at hkeep
    exact hkeep

end
end QLDPCEncoding.AdditiveFFT
