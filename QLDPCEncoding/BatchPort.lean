import QLDPCEncoding.BankWords
import QLDPCEncoding.PortStream

namespace QLDPCEncoding.AdditiveFFT.EvalTree.BankBatch
open PrefixAllocation TailEvaluation

variable {K : Type} [Fintype K] [DecidableEq K] {m L B d r : ℕ} {D : ℝ}
    {t : K → Task} {o : VisitOrder K} {u : VisitIndex o}
    {trees : ∀ i, EvalTree m L D (t i) B} {v : VisitIndex (nextOrder trees o)}
    {l : List K} (a : BankBatch trees l d) (p : BankPaths trees o u v)

abbrev banks := fun i => (a.W i).postBank
abbrev Wires := AdditionWires (Sources (fun i : l.toFinset => trees i.val))
    (FamilyOut (fun i : l.toFinset => t i.val)) (Scratch a.banks)

def requestKey (u : VisitIndex o) (v : VisitIndex (nextOrder trees o)) : a.Wires → ℕ :=
  let key : ↥l.toFinset ↪ ℕ := ⟨fun i => u.labels.code i.val,
    fun _ _ e => Subtype.ext (u.labels.code.injective e)⟩
  let inc := TableStep.includeRows (X := fun i => (trees i).boundary.dst.carrier)
    (Y := fun i => (t i).Out) l
  portKey a.banks key ∘ port a.banks inc (boundaryNumber t o u trees v)

def readKey (f : ∀ i, ScratchWords (a.W i).postBank.order (40+10*B)) :
    a.Wires → Counted (List Bool)
  | .inl ⟨i,x⟩ => p.outer (.inl ⟨i.val,x⟩)
  | .inr (.inl ⟨i,x⟩) => p.outer (.inr ⟨i.val,x⟩)
  | .inr (.inr ⟨i,x⟩) => p.inner i.val ((f i).run (bankWidth m) x)

theorem readKey_spec (s : Settings m L B (2^m) D) (hm : 4 ≤ m) (hb : B ≤ m)
    (h : ∀ i, Ready m L B (2^m) (r+1) D (t i)) (hv : volume t ≤ 2^m)
    (f : ∀ i, ScratchWords (a.W i).postBank.order (40+10*B))
    (hf : ∀ i x, let y := (f i).run (bankWidth m) x
                 y.value = digits (bankWidth m) (((a.W i).postBank.order.tag.encode x).val) ∧
                 y.work ≤ m^21) (x : a.Wires) :
    (a.readKey p f x).value = digits (bankWidth m) (a.requestKey u v x) ∧
    (a.readKey p f x).work ≤ 2*m^39+m^21 := by
  have hn : volume (nextFamily trees).task + volume t ≤ 2^(m+1) := by
    have := familyShrink trees s h
    rw [pow_succ]
    omega
  rcases x with ⟨i,x⟩|⟨i,x⟩|⟨i,x⟩
  · exact p.outer_spec hm hn (.inl ⟨i.val,x⟩)
  · exact p.outer_spec hm hn (.inr ⟨i.val,x⟩)
  · have hj := ((a.W i).postBank.order.tag.encode x).isLt.trans_le (bankTag_bound trees s hb h a i)
    exact p.inner_spec hm hv i.val (hj.trans_le (Nat.pow_le_pow_right (by decide)
      ((Nat.le_add_right _ _).trans (slotWidth_le hm)))) (hf i x).1 (hf i x).2

end QLDPCEncoding.AdditiveFFT.EvalTree.BankBatch
