import QLDPCEncoding.BoundaryNumber
import QLDPCEncoding.OffsetStream

namespace QLDPCEncoding.AdditiveFFT
open EvalTree VisitIndex TailEvaluation

variable {K : Type} [Fintype K] [DecidableEq K] (t : K → Task) (o : VisitOrder K)

def outputOffsets (w : ℕ) :=
  offsets (fun i => (t i).outputs.order.toVisitOrder) w o.items (digits w 0)

def outputPrefixDirectory :=
  directory (p := fun i => (t i).outputs.order.toVisitOrder)
    (fun i => VisitIndex.masks (t i).order) o.items 0

theorem outputOffsets_spec {m : ℕ} (hv : volume t ≤ 2^m) :
    let z := outputOffsets t o (m+1)
    z.value = (outputPrefixDirectory t o).map (fun x => digits (m+1) x.2.1) ∧
      (∀ x ∈ outputPrefixDirectory t o, x.2.1 < 2^(m+1)) ∧
      z.work ≤ volume t * 9 * (m+1) := by
  have hs : (o.items.map fun i => (t i).outputs.order.items.length).sum = volume t := by
    rw [← rowSum o.unique,visitAll]
    apply Finset.sum_congr rfl
    intro i _
    exact (t i).outputs.order.length.trans (t i).outputSize
  have hc : o.items.length ≤ volume t := by
    rw [visitLength]
    calc
      _ = ∑ _i : K, 1 := by simp
      _ ≤ _ := Finset.sum_le_sum fun i _ => Nat.one_le_two_pow
  obtain ⟨he,hw⟩ := offsets_spec (p := fun i => (t i).outputs.order.toVisitOrder)
    (fun i => VisitIndex.masks (t i).order) o.items (m+1) 0 (by omega)
  refine ⟨he,directory_fits _ _ _ _ ?_,hw.trans (Nat.mul_le_mul_right _ ?_)⟩
  · rw [pow_succ]
    have : 0 < 2^m := by positivity
    omega
  · omega

theorem boundaryOffsets {m L B r : ℕ} {D : ℝ}
    (trees : ∀ i, EvalTree m L D (t i) B) (s : Settings m L B (2^m) D)
    (h : ∀ i, Ready m L B (2^m) (r+1) D (t i)) (hv : volume t ≤ 2^m) (hm : 4 ≤ m) :
    (outputOffsets t o (m+1)).work +
      (outputOffsets (nextFamily trees).task (nextOrder trees o) (m+1)).work ≤ 2^m*m^4 := by
  have hn : volume (nextFamily trees).task ≤ 2^m := by have := familyShrink trees s h; omega
  have ha := (outputOffsets_spec t o hv).2.2
  have hb := (outputOffsets_spec _ (nextOrder trees o) hn).2.2
  apply (Nat.add_le_add ha hb).trans
  calc
    _ ≤ 2^m*9*(m+1) + 2^m*9*(m+1) := by gcongr
    _ = 2^m*(18*(m+1)) := by ring
    _ ≤ _ := by
      apply Nat.mul_le_mul_left
      rw [pow_succ]
      have := Nat.mul_le_mul_right m (Nat.pow_le_pow_left hm 3)
      omega

end QLDPCEncoding.AdditiveFFT
