import QLDPCEncoding.AttachLevel

namespace QLDPCEncoding.AdditiveFFT
open EvalTree

/-- Descend on all current roots, run the next interval, and restore the
root tables in integer-packed batches using a single shared scratch pool. -/
def compileForest (m L B k q : ℕ) : ℕ → {K : Type} → [Fintype K] → [DecidableEq K] →
    (t : K → Task) → VisitOrder K → Option (ForestImage t q)
  | 0, _, _, _, t, o => some (terminalImage t o m q)
  | r+1, _, _, _, t, o =>
    match h : compileLevel m L B k q t o with
    | none => none
    | some c =>
      (compileForest m L B k q r c.next.task c.next.order).map
        (c.attach o (compileLevel_linked h))

variable {K : Type} [Fintype K] [DecidableEq K] {m L B k q : ℕ} {D : ℝ}

theorem compileForest_spec (s : Settings m L B q D) (hk : D = (m:ℝ)/2-k)
    (r : ℕ) (t : K → Task) (o : VisitOrder K) (h : ∀ i, Ready m L B q r D (t i)) :
    ∃ (w : Bank) (P : Shared (familyValue t) w.index.carrier (Fin (3*q))),
      compileForest m L B k q r t o = some (StepImage.ofShared w P) ∧
      Fintype.card w.index.carrier ≤ 9*volume t ∧
      P.step.program.gates ≤ gateLimit m L B r (volume t) ∧
      q*P.step.program.depth ≤ depthLimit m L B q r (volume t) ∧
      P.step.program.depth =
        (planIntervals m L B k q r (o.items.map (codeOf t))).depth m L B ∧
      LayerBlock (emitTerminal m
        (planIntervals m L B k q r (o.items.map (codeOf t))).terminal).value
        (r * (B*(12*(10*L+1)+12))) P.step.program.layers := by
  induction r generalizing K with
  | zero =>
    obtain ⟨P,he,w,g,d,block⟩ := terminalImage_spec t o m q (fun i => (h i).1)
    refine ⟨terminalBank t o,P,by rw [compileForest,he],?_⟩
    rw [d,w]
    refine ⟨by omega,?_,?_,rfl,by simpa only [planIntervals,zero_mul] using block⟩ <;>
      simp only [depthLimit,gateLimit,pow_zero,Nat.div_one,zero_mul,add_zero] <;> omega
  | succ r ih =>
    obtain ⟨a,W,P,A,hl,hd,hg,hw,ga,da⟩ := compileLevel_spec o s hk h
    change compileLevel m L B k q t o = some (checkedLevel a o W P A) at hl
    obtain ⟨w,p,hp,wp,gp,dp,ep,block⟩ := ih _ (nextOrder a o) (familyReady a h)
    obtain ⟨v,Q,hq,wq,gq,dq,keep⟩ := attach_spec a o W P A w p
    rw [hd,da,packTasks_eq o s hk] at dq
    rw [hg,ga] at gq
    rw [hw] at wq
    have small := fun i => (h i).2.2.2
    obtain ⟨hs,hc⟩ := familyCharges a s h
    have hv := familyShrink a s h
    obtain ⟨hcost,htime⟩ := accumulate m L B q r _ _ _ hv (packedCount o s small)
    refine ⟨v,Q,?_,?_,?_,?_,?_⟩
    · rw [compileForest]
      split
      · rename_i he
        rw [hl] at he
        contradiction
      · rename_i c he
        obtain rfl := Option.some.inj (he.symm.trans hl)
        change (compileForest m L B k q r (nextFamily a).task (nextOrder a o)).map _ = _
        rw [hp]
        exact congrArg some hq
    · omega
    · change Q.step.program.gates = _ + _ + (2*_ + volume t) at gq
      omega
    · rw [dq,mul_add,mul_add,← mul_assoc q (batches _ _ _).length]
      exact le_trans (Nat.add_le_add_right (Nat.add_le_add_left dp _) _) htime
    · have he : (o.items.map (codeOf t)).flatMap
          (fun x => frontierScan m L B x.dim x.cap) =
          (nextOrder a o).items.map (codeOf (nextFamily a).task) := by
        rw [List.flatMap_map]
        exact (nextOrder_eq a o).symm
      rw [planIntervals]
      constructor
      · rw [dq,ep]
        dsimp only [ForestPlan.depth,List.foldr_cons]
        rw [he,(packCodes_spec o s hk t).1,List.length_map]
      · dsimp only
        rw [he]
        simpa only [hd,Nat.succ_mul,add_comm] using keep block

end QLDPCEncoding.AdditiveFFT
