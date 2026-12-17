import QLDPCEncoding.TerminalEmission
import QLDPCEncoding.BlockPlacement
import QLDPCEncoding.PackedInterval

namespace QLDPCEncoding.AdditiveFFT.EvalTree
noncomputable section
open Finset
variable {m L B q : ℕ} {D : ℝ} {K : Type} [Fintype K] [DecidableEq K]
  {t : K → Task} {n : K → ℕ} (trees : ∀ i, EvalTree m L D (t i) (n i))

def forestDown : Bits (FamilyIn t) →ₗ[Bit] Bits (Σ i, (trees i).boundary.src.carrier) :=
  CleanAddition.blockMap fun i => (trees i).boundary.down

def forestSolve : Bits (Σ i, (trees i).boundary.src.carrier) →ₗ[Bit] Bits (Sources trees) :=
  CleanAddition.blockMap fun i => (trees i).boundary.solve

omit [Fintype K] [DecidableEq K] in
theorem forestCorrect :
    (batchMap trees).comp ((forestSolve trees).comp (forestDown trees)) = familyValue t := by
  apply LinearMap.ext
  intro x
  funext y
  obtain ⟨i,y⟩ := y
  exact congrFun (LinearMap.congr_fun (trees i).boundary.correct (fun j => x ⟨i,j⟩)) y

theorem downCircuit (o : VisitOrder K) (hn : ∀ i, n i ≤ B) :
    ∃ (W : ∀ i, CompiledTree (t i))
      (P : Forward (forestDown trees) (Σ i, (W i).preBank.index.carrier)),
      Fintype.card (Σ i, (W i).preBank.index.carrier) = ∑ i, (trees i).coefficientSpace ∧
      P.prog.gates = ∑ i, (trees i).preparation ∧
      P.prog.depth = B*(12*(10*L+1)+12) ∧
      (∀ i, buildTree m L (n i) (t i) = some (W i)) ∧
      parallelPrepare o (fun i => (W i).preparePass L (n i)) (B*(12*(10*L+1)+12)) =
        ⟨Σ i, (trees i).boundary.src.carrier,P.image⟩ := by
  choose W issued matched using fun i => (trees i).buildTree_spec
  choose P hd hg hw hi using fun i => descent (matched i)
  obtain ⟨Q,dq,gq,hq⟩ := Forward.parallelImage o P (B*(12*(10*L+1)+12))
    (fun i => (hd i).trans (Nat.mul_le_mul_right _ (hn i)))
  refine ⟨W,Q,?_,?_,dq,issued,?_⟩
  · simp only [Fintype.card_sigma,hw]
  · simpa only [hg] using gq
  · rw [funext hi]
    exact congrArg (fun z => (⟨Σ i, (trees i).boundary.src.carrier,z⟩ :
      PreparePass (FamilyIn t) (Σ i, (W i).preBank.index.carrier))) hq.symm


theorem last (o : VisitOrder K) (ht : ∀ i, (t i).dim ≤ m) (q : ℕ) :
    ∃ P : Shared (familyValue t) (FinalTables t) (Fin (3*q)),
      Fintype.card (FinalTables t) = (∑ i, (t i).volume) ∧
      P.step.program.gates ≤ (2*m+1)*(∑ i, (t i).volume) ∧
      P.step.program.depth = 2*m+1 ∧
      P.step.program.layers = CNOT.embedLayers ⟨Sum.inl,Sum.inl_injective⟩
        (Pass.parallel o (fun i => terminalPass (t i)) (2*m+1)).layers ∧
      P.output = (Pass.parallel o (fun i => terminalPass (t i)) (2*m+1)).output ∧
      LayerBlock (emitTerminal m (o.items.map (codeOf t))).value 0 P.step.program.layers := by
  obtain ⟨R,dr,gr,he,hr⟩ := terminalParallel t o m ht
  refine ⟨⟨Shared.leftLift R.prog,R.output,R.correct⟩,?_,
    (TableProgram.placeGates _ _).le.trans gr,(TableProgram.placeDepth _ _).trans dr,?_,?_,?_⟩
  · simp [FinalTables,Fintype.card_sigma,TerminalSpace,Task.volume,Task.dim]
  · rw [← he]; rfl
  · rw [← he]; rfl
  let key := fun i => o.items.idxOf i
  let f : FamilyIn t ⊕ FinalTables t ↪ NamedSite :=
    ⟨locateTerminal t key,locateTerminal_inj t (orderIndex o)⟩
  refine ⟨_,f,⟨Sum.inl,Sum.inl_injective⟩,R.prog.layers,[],[],rfl,?_,?_⟩
  · rw [emitTerminal,tagged_eq]
    exact hr key
  · rw [List.nil_append,List.append_nil]
    rfl

end
end QLDPCEncoding.AdditiveFFT.EvalTree
