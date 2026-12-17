import QLDPCEncoding.BoundaryQuery
import QLDPCEncoding.PortWords
import QLDPCEncoding.ScratchPlan

namespace QLDPCEncoding.AdditiveFFT.BankPaths
open EvalTree VisitIndex TailEvaluation BinaryAddress FastLine.NumericRows

variable {K : Type} [Fintype K] [DecidableEq K] {m L B : ℕ} {D : ℝ}
    {t : K → Task} {o : VisitOrder K} {u : VisitIndex o}
    {trees : ∀ i, EvalTree m L D (t i) B} {v : VisitIndex (nextOrder trees o)}
    (p : BankPaths trees o u v)

theorem fieldWidth (hm : 4 ≤ m) : m+1 ≤ bankWidth m :=
  (show m+1 ≤ slotWidth m by unfold slotWidth; omega).trans
    ((Nat.le_add_right _ _).trans (slotWidth_le hm))

theorem pairPrice (hm : 4 ≤ m) : 30*(1+bankWidth m)^2 ≤ m^20 := by
  apply le_trans _ (restorePrice_le hm)
  unfold recordPrice
  gcongr <;> omega

def outer (x : BatchMemory trees) : Counted (List Bool) := do
  let a ← queryBoundary trees o p.curr.binary.path p.next.binary.path x
  boundaryWord (m+1) (bankWidth m) a

theorem outer_spec (hm : 4 ≤ m)
    (hv : volume (nextFamily trees).task + volume t ≤ 2^(m+1)) (x : BatchMemory trees) :
    let n := (boundaryNumber t o u trees v x).val
    (p.outer x).value = digits (bankWidth m) (Nat.pair 0 n) ∧
    (p.outer x).work ≤ 2*m^39+m^21 := by
  obtain ⟨he,hc⟩ := p.boundary x
  obtain ⟨ha,hb⟩ := boundaryWord_spec (fieldWidth hm)
    ((boundaryNumber t o u trees v x).isLt.trans_le hv)
  simp only [outer,Counted.bind_value,Counted.bind_work,he,ha]
  exact ⟨trivial,Nat.add_le_add hc (hb.trans ((pairPrice hm).trans
    (Nat.pow_le_pow_right (by omega) (by decide))))⟩

def inner (i : K) (tag : Counted (List Bool)) : Counted (List Bool) := do
  let a ← (p.curr.binary.path i).run
  let b ← tag
  scratchWord (m+1) (bankWidth m) a b

theorem inner_spec (hm : 4 ≤ m) (hv : volume t ≤ 2^m) (i : K)
    {j : ℕ} (hj : j < 2^bankWidth m) {tag : Counted (List Bool)}
    (he : tag.value = digits (bankWidth m) j) (hc : tag.work ≤ m^21) :
    (p.inner i tag).value = digits (bankWidth m) (Nat.pair (u.labels.code i + 1) j) ∧
    (p.inner i tag).work ≤ 2*m^39+m^21 := by
  have ho : o.items.length ≤ 2^m := by rw [visitLength]; exact (rootsBound t).trans hv
  have hi : u.rank i < o.items.length := (u.labels.tag.encode i).isLt
  have hd : u.rank i+1 < 2^(m+1) := by rw [pow_succ]; omega
  obtain ⟨ha,hb⟩ := scratchWord_spec (fieldWidth hm)
    (show m+1 ≤ rankWidth m by unfold rankWidth; omega) hd hj
  simp only [inner,Counted.bind_value,Counted.bind_work,he,(p.curr.binary.spec i).1,ha]
  have := (hb.trans (pairPrice hm)).trans (Nat.pow_le_pow_right (by omega) (by decide : 20 ≤ 39))
  have := p.rank i
  exact ⟨rfl,by omega⟩

end QLDPCEncoding.AdditiveFFT.BankPaths
