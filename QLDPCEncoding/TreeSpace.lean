import QLDPCEncoding.NodeSpace

namespace QLDPCEncoding.AdditiveFFT

variable {t : Task} {m L n : ℕ} {D : ℝ}

theorem inputSpace (t : Task) : t.inputs.order.Fits (2^t.dim) := by
  have hp : 0 < t.inputs.order.items.length :=
    List.length_pos_of_mem (t.inputs.order.all ⟨∅,by simp⟩)
  exact Nat.le_mul_of_pos_right _ hp

theorem familySpace {K : Type} [Fintype K] [DecidableEq K] {b : ℕ}
    (v : VisitOrder K) (f : K → Bank) (h : ∀ i, (f i).order.Fits b) :
    (Bank.family v f).order.Fits (Fintype.card K * b) := by
  have he : (WireOrder.labels v).tag.bound = Fintype.card K := (WireOrder.labels v).length
  rw [← he]
  exact WireOrder.fitsFamily (WireOrder.labels v) _ h

theorem labelSpace (s : Transition t m L D) : Fintype.card s.labels.carrier ≤ 2^(t.dim+1) := by
  let f : s.labels.carrier → FamilyIn s.children := fun j => ⟨j,⟨∅,by simp⟩⟩
  have hi : Function.Injective f := fun _ _ e => congrArg Sigma.fst e
  rw [pow_succ,mul_comm]
  exact (Fintype.card_le_of_injective f hi).trans
    (s.preOutput.trans (Nat.mul_le_mul_left _ t.inputSize))

def treeFactor (d n : ℕ) := 2^((d+1)*(n+1))

theorem treeStep (s : Transition t m L D) {a : WireOrder (PrepWork s.groups)}
    {b : WireOrder (Σ i, (s.groups i).scratch.carrier)}
    {v : PrepWork s.groups ≃ s.preWork.carrier}
    {u : (Σ i, (s.groups i).scratch.carrier) ≃ s.postWork.carrier}
    (hs : buildNode m L t = some (s.program a b v u))
    (ys : ∀ j, CompiledTree (s.children j))
    (ih : ∀ j, (ys j).preBank.order.Fits (treeFactor t.dim n) ∧
      (ys j).postBank.order.Fits (treeFactor t.dim n)) :
    let c := CompiledTree.split (s.program a b v u) ys
    c.preBank.order.Fits (treeFactor t.dim (n+1)) ∧
      c.postBank.order.Fits (treeFactor t.dim (n+1)) := by
  have he : 2^t.dim ≤ treeFactor t.dim n :=
    Nat.pow_le_pow_right (by decide) ((Nat.le_succ _).trans (Nat.le_mul_of_pos_right _ (by omega)))
  have hh : Fintype.card s.labels.carrier * treeFactor t.dim n ≤ treeFactor t.dim (n+1) := by
    unfold treeFactor
    rw [Nat.mul_succ (t.dim+1) (n+1),pow_add,mul_comm _ (2^(t.dim+1))]
    exact Nat.mul_le_mul_right _ (labelSpace s)
  have hx := he.trans (show treeFactor t.dim n ≤ treeFactor t.dim (n+1) from
    Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ (by omega)))
  have hi := familySpace s.visit (fun i => (s.children i).inputs) (fun i =>
    (inputSpace _).mono ((Nat.pow_le_pow_right (by decide : 0 < 2)
      (show (s.children i).dim ≤ t.dim from
        (Nat.le_add_right _ _).trans (s.shape i).2.1)).trans he))
  obtain ⟨ha,hb⟩ := nodeSpace hs
  have hp := familySpace s.visit (fun i => (ys i).preBank) (fun i => (ih i).1)
  have hq := familySpace s.visit (fun i => (ys i).postBank) (fun i => (ih i).2)
  have ho : t.outputs.order.Fits (treeFactor t.dim (n+1)) :=
    (WireOrder.denseMasks t.order).mono Nat.one_le_two_pow
  exact ⟨((hi.mono hh).append (ha.mono hx)).append (hp.mono hh),
    (hq.mono hh).append (ho.append (hb.mono hx))⟩

theorem generatedSpace (e : EvalTree m L D t n) {c : CompiledTree t}
    (hc : buildTree m L n t = some c) :
    c.preBank.order.Fits (treeFactor t.dim n) ∧
      c.postBank.order.Fits (treeFactor t.dim n) := by
  induction e with
  | leaf =>
    rw [buildTree] at hc
    cases hc
    exact ⟨WireOrder.fitsEmpty,WireOrder.fitsEmpty⟩
  | @split t n s cs ih =>
    obtain ⟨a,b,v,u,hs⟩ := s.buildNode_spec
    choose ys he _ using fun i => (cs i).buildTree_spec
    have eq : (fun j => if s.stop j then some (CompiledTree.leaf (s.children j))
        else buildTree m L n (s.children j)) = fun j => some (ys j) := by
      funext j
      rw [← he j]
      split <;> rfl
    rw [buildTree,hs,Option.bind_some] at hc
    change collectChildren (s.program a b v u) (fun j => if s.stop j then
      some (.leaf (s.children j)) else buildTree m L n (s.children j)) = _ at hc
    have hx := (congrArg (collectChildren (s.program a b v u)) eq).symm.trans hc
    have hr (z : ConnectedNode t) (f : ∀ i, CompiledTree (z.children i)) :
        collectChildren z (fun j => some (f j)) = some (.split z f) := by
      rw [collectChildren,dif_pos (by simp)]
      rfl
    replace hx := (hr (s.program a b v u) ys).symm.trans hx
    cases hx
    apply treeStep s hs ys
    intro j
    have hm : treeFactor (s.children j).dim (if s.stop j then 0 else n) ≤ treeFactor t.dim n := by
      have := (s.shape j).2.1
      unfold treeFactor
      apply Nat.pow_le_pow_right (by decide)
      apply Nat.mul_le_mul (by omega)
      split <;> omega
    exact ⟨((ih j (he j)).1.mono hm),((ih j (he j)).2.mono hm)⟩

end QLDPCEncoding.AdditiveFFT
