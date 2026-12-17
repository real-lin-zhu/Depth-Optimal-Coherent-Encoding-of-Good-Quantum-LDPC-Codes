import QLDPCEncoding.TreePass
import QLDPCEncoding.TreeCost
import QLDPCEncoding.NodeSchedule
import QLDPCEncoding.Forward

namespace QLDPCEncoding
noncomputable section

def Forward.skip (I : Type) [DecidableEq I] :
    Forward (LinearMap.id : Bits I →ₗ[Bit] Bits I) Empty where
  prog := ⟨[],by simp [CNOT.ValidLayers]⟩
  output := ⟨Sum.inl,Sum.inl_injective⟩
  correct _ := rfl

namespace AdditiveFFT.EvalTree
open Finset

variable {m L n : ℕ} {D : ℝ} {t : Task}

/-- A boundary consists of one pair of registers per terminal task. -/
structure Boundary (t : Task) where
  src : Index
  dst : Index
  down : Bits t.In →ₗ[Bit] Bits src.carrier
  solve : Bits src.carrier →ₗ[Bit] Bits dst.carrier
  up : Bits dst.carrier →ₗ[Bit] Bits t.Out
  correct : up.comp (solve.comp down) = t.value

def Boundary.node (s : Transition t m L D)
    (b : ∀ i, Boundary (s.children i)) : Boundary t where
  src := ⟨Σ i, (b i).src.carrier⟩
  dst := ⟨Σ i, (b i).dst.carrier⟩
  down := (CleanAddition.blockMap fun i => (b i).down).comp s.pre
  solve := CleanAddition.blockMap fun i => (b i).solve
  up := s.post.comp (CleanAddition.blockMap fun i => (b i).up)
  correct := by
    apply LinearMap.ext
    intro x
    rw [← s.correct]
    apply congrArg s.post
    funext y
    obtain ⟨i,y⟩ := y
    exact congrFun (LinearMap.congr_fun (b i).correct (fun j => s.pre x ⟨i,j⟩)) y

def boundary {t : Task} {n : ℕ} : EvalTree m L D t n → Boundary t
  | .leaf t => ⟨⟨t.In⟩,⟨t.Out⟩,LinearMap.id,t.value,LinearMap.id,rfl⟩
  | .split s cs => Boundary.node s fun i => boundary (cs i)

theorem boundaryWidth (tree : EvalTree m L D t n) :
    Fintype.card tree.boundary.dst.carrier = tree.leaves := by
  induction tree with
  | leaf t => exact t.outputSize
  | split s cs ih =>
    change Fintype.card (Σ i, (cs i).boundary.dst.carrier) = _
    rw [Fintype.card_sigma,leaves]
    exact sum_congr rfl (fun i _ => ih i)

theorem ascent {tree : EvalTree m L D t n} {c : CompiledTree t} (h : c.Matches tree) :
    ∃ P : Forward tree.boundary.up c.postBank.index.carrier,
      P.prog.depth ≤ n * combineDepth L ∧ P.prog.gates = tree.recombination ∧
      Fintype.card c.postBank.index.carrier ≤ 5 * tree.internal Task.volume ∧
      c.returnPass L n = ⟨tree.boundary.dst.carrier,P.image⟩ := by
  induction h with
  | leaf t => exact ⟨Forward.skip t.Out,by change 0 ≤ _; omega,
      rfl,(by change Fintype.card Empty ≤ _; simp),rfl⟩
  | @split t n s cs a b v u ys _ ih =>
    choose P hd hg hw hp using ih
    obtain ⟨Q,dq,gq,hq⟩ := Forward.parallelImage s.visit P (n*combineDepth L) (fun i =>
      (hd i).trans (Nat.mul_le_mul_right _ (by split <;> omega)))
    let e : s.postWork.carrier ≃ (Bank.ofOrder b).index.carrier := u.symm
    let B := s.B.onBank e
    refine ⟨Q.link (Forward.start B),?_,?_,?_,?_⟩
    · apply le_of_eq
      refine (Forward.linkCost Q (Forward.start B)).2.trans ?_
      rw [dq,Nat.succ_mul n]
      exact congrArg (_ + ·) ((CNOT.embedLayers_depth _ _).trans s.postDepth)
    · refine (Forward.linkCost Q (Forward.start B)).1.trans ?_
      rw [gq,recombination,add_comm]
      simp only [hg]
      exact congrArg (· + _) (CNOT.embedLayers_gateCount _ _)
    · have hs := sum_le_sum (s := univ) fun j _ => hw j
      rw [← mul_sum] at hs
      change Fintype.card ((Σ j, (ys j).postBank.index.carrier) ⊕
        t.Out ⊕ (Bank.ofOrder b).index.carrier) ≤ _
      simp only [Fintype.card_sum,Fintype.card_sigma,Task.outputSize,internal,mul_add]
      rw [← Fintype.card_congr e]
      have w := s.postSpace
      omega
    · let U := fun i => (ys i).postBank.index.carrier
      have he : parallelReturn s.visit (fun i => (ys i).returnPass L
            (if s.stop i then 0 else n)) (n*combineDepth L) =
          ⟨_,Q.image⟩ := by
        rw [funext hp,hq]
        rfl
      exact congrArg (fun z : ReturnPass (FamilyOut s.children) (Σ i, U i) =>
        (⟨z.1,z.2.link (Forward.start B).image⟩ :
          ReturnPass t.Out ((Σ i, U i) ⊕ t.Out ⊕ (Bank.ofOrder b).index.carrier))) he

theorem descent {tree : EvalTree m L D t n} {c : CompiledTree t} (h : c.Matches tree) :
    ∃ P : Forward tree.boundary.down c.preBank.index.carrier,
      P.prog.depth ≤ n * (12*(10*L+1)+12) ∧ P.prog.gates = tree.preparation ∧
      Fintype.card c.preBank.index.carrier = tree.coefficientSpace ∧
      c.preparePass L n = ⟨tree.boundary.src.carrier,P.image⟩ := by
  induction h with
  | leaf t => exact ⟨Forward.skip t.In,by change 0 ≤ _; omega,
      rfl,(by change Fintype.card Empty = _; simp [coefficientSpace]),rfl⟩
  | @split t n s cs a b v u ys _ ih =>
    choose P hd hg hw hp using ih
    obtain ⟨Q,dq,gq,hq⟩ := Forward.parallelImage s.visit P (n*(12*(10*L+1)+12)) (fun i =>
      (hd i).trans (Nat.mul_le_mul_right _ (by split <;> omega)))
    let e : s.preWork.carrier ≃ (Bank.ofOrder a).index.carrier := v.symm
    let A := s.A.onBank e
    refine ⟨(Forward.start A).link Q,?_,?_,?_,?_⟩
    · apply le_of_eq
      refine (Forward.linkCost (Forward.start A) Q).2.trans ?_
      rw [dq,Nat.succ_mul n,add_comm]
      exact congrArg (_ + ·) ((CNOT.embedLayers_depth _ _).trans s.preDepth)
    · refine (Forward.linkCost (Forward.start A) Q).1.trans ?_
      rw [gq,preparation]
      simp only [hg]
      exact congrArg (· + _) (CNOT.embedLayers_gateCount _ _)
    · change Fintype.card ((FamilyIn s.children ⊕ (Bank.ofOrder a).index.carrier) ⊕
        (Σ j, (ys j).preBank.index.carrier)) = _
      simp only [Fintype.card_sum,Fintype.card_sigma,coefficientSpace,hw]
      rw [← Fintype.card_congr e]
      omega
    · let U := fun i => (ys i).preBank.index.carrier
      have he : parallelPrepare s.visit (fun i => (ys i).preparePass L
            (if s.stop i then 0 else n)) (n*(12*(10*L+1)+12)) =
          ⟨_,Q.image⟩ := by
        rw [funext hp,hq]
        rfl
      exact congrArg (fun z : PreparePass (FamilyIn s.children) (Σ i, U i) =>
        (⟨z.1,(Forward.start A).image.link z.2⟩ :
          PreparePass t.In ((FamilyIn s.children ⊕ (Bank.ofOrder a).index.carrier) ⊕
            (Σ i, U i)))) he

end AdditiveFFT.EvalTree
end
end QLDPCEncoding
