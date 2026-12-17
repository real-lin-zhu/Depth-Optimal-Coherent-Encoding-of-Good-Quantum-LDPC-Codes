import QLDPCEncoding.IntervalImage
import QLDPCEncoding.CompiledFrontier
import QLDPCEncoding.NumericPacking

namespace QLDPCEncoding.AdditiveFFT
open EvalTree

variable {K : Type} [Fintype K] [DecidableEq K] {t : K → Task}

structure LevelCode (t : K → Task) (q : ℕ) where
  memory : Bank
  prepare : PreparePass (FamilyIn t) memory.index.carrier
  next : CompiledFrontier
  restore : IntervalCode t q

def compileLevel (m L B k q : ℕ) (t : K → Task) (o : VisitOrder K) :
    Option (LevelCode t q) :=
  let cs := fun i => buildTree m L B (t i)
  if h : ∀ i, (cs i).isSome = true then
    let W := fun i => (cs i).get (h i)
    let bs := (packTasks o t m k q).value.2
    (finishInterval W (fun i => (W i).returnPass L B) q (B*combineDepth L) bs).map fun post =>
      ⟨Bank.family o (fun i => (W i).preBank),
        parallelPrepare o (fun i => (W i).preparePass L B) (B*(12*(10*L+1)+12)),
        CompiledFrontier.join o (fun i => (W i).frontier),post⟩
  else none

variable {m L B k q r : ℕ} {D : ℝ}

theorem compileLevel_spec (o : VisitOrder K) (s : Settings m L B q D)
    (hk : D = (m : ℝ)/2-k) (hr : ∀ i, Ready m L B q (r+1) D (t i)) :
    ∃ (trees : ∀ i, EvalTree m L D (t i) B)
      (W : ∀ i, CompiledTree (t i))
      (P : Forward (forestDown trees) (Σ i, (W i).preBank.index.carrier))
      (A : CleanAddition (batchMap trees) (Fin (3*q))),
      compileLevel m L B k q t o = some
        ⟨Bank.family o (fun i => (W i).preBank),
          ⟨Σ i, (trees i).boundary.src.carrier,P.image⟩,
          (Frontier.join fun i => (trees i).frontier).code
            (o.join fun i => (trees i).frontierOrder),⟨Sources trees,A.layers⟩⟩ ∧
      P.prog.depth = B*(12*(10*L+1)+12) ∧
      P.prog.gates = ∑ i, (trees i).preparation ∧
      Fintype.card (Σ i, (W i).preBank.index.carrier) = ∑ i, (trees i).coefficientSpace ∧
      A.layers.flatten.length = 2*(∑ i, (trees i).recombination) + ∑ i, (t i).volume ∧
      A.layers.length = (packTasks o t m k q).value.2.length * (2*(B*combineDepth L)+1) := by
  have ex (i : K) := growTree s.hpow s.hd B (t i) (hr i).1 (hr i).first.1 (hr i).first.2
  let trees := fun i => Classical.choice (ex i)
  obtain ⟨W,P,hw,hg,hd,issued,prep⟩ := downCircuit trees o (B := B) (fun _ => le_rfl)
  obtain ⟨A,ga,da,ha⟩ := packed trees o s.pos (fun i => (hr i).2.2.2) (B := B) (fun _ => le_rfl)
  have he := IntervalPlacement.compiled trees ha
  have hf (i : K) : (W i).frontier = (trees i).frontier.code (trees i).frontierOrder := by
    obtain ⟨c,hc,hm⟩ := (trees i).buildTree_spec
    rw [Option.some.inj ((issued i).symm.trans hc)]
    exact hm.frontier
  refine ⟨trees,W,P,A,?_,hd,hg,hw,ga,by rw [packTasks_eq o s hk]; exact da⟩
  unfold compileInterval at he
  unfold compileLevel
  rw [funext issued] at he ⊢
  simp only [Option.isSome_some,dif_pos,implies_true,Option.get_some] at he ⊢
  rw [packTasks_eq o s hk,he,Option.map_some,prep,funext hf]
  rfl

end QLDPCEncoding.AdditiveFFT
