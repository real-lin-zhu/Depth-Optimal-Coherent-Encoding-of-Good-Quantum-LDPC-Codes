import QLDPCEncoding.BatchPort

namespace QLDPCEncoding.AdditiveFFT.EvalTree
open PrefixAllocation TailEvaluation

variable {K : Type} [Fintype K] [DecidableEq K] {m L B d r : ℕ} {D : ℝ}
    {t : K → Task} {o : VisitOrder K} {u : VisitIndex o}
    {trees : ∀ i, EvalTree m L D (t i) B} {v : VisitIndex (nextOrder trees o)}
    {l : List K} (p : BankPaths trees o u v)

def BankBatch.streamed (a : BankBatch trees l d) (p : BankPaths trees o u v) : Prop :=
  let xs := portRequests a.banks a.order.items a.layers
  ∃ f : ∀ i, ScratchWords (a.W i).postBank.order (40+10*B),
    let z := portStream (a.readKey p f) xs
    z.value = (xs.map (a.requestKey u v)).map (digits (bankWidth m)) ∧
    z.work ≤ (BankBatch.run trees u.labels.code (boundaryNumber t o u trees v)
      a (bankWidth m)).work * (2*m^39+m^21)

def BankPlan.streamed (p : BankPaths trees o u v) :
    {bs : List (List K)} → BankPlan trees d bs → Prop
  | _,.nil => True
  | _,.cons a z => a.streamed p ∧ streamed p z

theorem streamPlan (s : Settings m L B (2^m) D) (hm : 4 ≤ m) (hb : B ≤ m)
    (h : ∀ i, Ready m L B (2^m) (r+1) D (t i)) (hv : volume t ≤ 2^m)
    {bs : List (List K)} (plan : BankPlan trees d bs) : BankPlan.streamed p plan := by
  induction plan with
  | nil => trivial
  | cons a z ih =>
    have ht := planTags trees s hm hb h (BankPlan.cons a z)
    rw [BankPlan.tags] at ht
    choose f hf using ht.1
    refine ⟨?_,ih⟩
    unfold BankBatch.streamed
    intro xs
    obtain ⟨he,hc⟩ := portStream_spec (a.readKey_spec p s hm hb h hv f hf) xs
    refine ⟨f,he,hc.trans (Nat.mul_le_mul_right _ ?_)⟩
    unfold xs
    rw [portRequests_length]
    dsimp only [BankBatch.run]
    apply le_trans _ (Nat.le_add_left _ _)
    apply le_trans _ (Nat.le_mul_of_pos_right _ (by positivity))
    change _ ≤ total (fun i => (a.W i).postBank.order.items.length) a.order.items +
      4*a.layers.flatten.length
    exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (by decide : 2 ≤ 4)) _

end QLDPCEncoding.AdditiveFFT.EvalTree
