import QLDPCEncoding.BankKeyBits
import QLDPCEncoding.IndexedForest

namespace QLDPCEncoding.AdditiveFFT
open EvalTree

variable {K : Type} [Fintype K] [DecidableEq K] (t : K → Task) (o : VisitOrder K)
    (u : VisitIndex o)

def outputIndex : VisitIndex (outputOrder o t) :=
  u.join (p := fun i => (t i).outputs.order.toVisitOrder)
    (fun i => VisitIndex.masks (t i).order)

theorem outputLength : (outputOrder o t).items.length = volume t := by
  rw [visitLength]
  change Fintype.card (Σ i, (t i).Out) = _
  rw [Fintype.card_sigma]
  simp only [Task.outputSize,volume]

def outputNumber : FamilyOut t ↪ Fin (volume t) :=
  (outputIndex t o u).labelTag.encode.trans (finCongr (outputLength t o)).toEmbedding

variable {m L B : ℕ} {D : ℝ} (trees : ∀ i, EvalTree m L D (t i) B)

def boundaryNumber (v : VisitIndex (nextOrder trees o)) :
    BatchMemory trees ↪ Fin (volume (nextFamily trees).task + volume t) :=
  let f := (nextFamily trees).dst.symm.toEmbedding.trans
    (outputNumber (nextFamily trees).task (nextOrder trees o) v)
  (Function.Embedding.sumMap f (outputNumber t o u)).trans finSumFinEquiv.toEmbedding

theorem boundaryNumber_size {r : ℕ} (s : Settings m L B (2^m) D)
    (h : ∀ i, Ready m L B (2^m) (r+1) D (t i)) (hv : volume t ≤ 2^m) :
    volume (nextFamily trees).task + volume t ≤ 2^slotWidth m := by
  have hs := familyShrink trees s h
  apply le_trans _ (Nat.pow_le_pow_right (by decide : 0 < 2)
    (show m+1 ≤ slotWidth m by unfold slotWidth; omega))
  rw [pow_succ]
  omega

theorem boundaryPair {r : ℕ} (s : Settings m L B (2^m) D)
    (h : ∀ i, Ready m L B (2^m) (r+1) D (t i)) (hv : volume t ≤ 2^m)
    (hm : 4 ≤ m) (v : VisitIndex (nextOrder trees o)) (i : BatchMemory trees) :
    let n := (boundaryNumber t o u trees v i).val
    let z := bankPair m 0 n
    Nat.pair 0 n < 2^bankWidth m ∧
    z.value = TailEvaluation.digits (bankWidth m) (Nat.pair 0 n) ∧
    z.work ≤ 24*(1+bankWidth m)^2 :=
  bankPair_spec hm 0 _ (by positivity)
    ((boundaryNumber t o u trees v i).isLt.trans_le (boundaryNumber_size t trees s h hv))

end QLDPCEncoding.AdditiveFFT
