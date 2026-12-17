import QLDPCEncoding.CutoffScan
import QLDPCEncoding.SectionListing

namespace QLDPCEncoding.AdditiveFFT
open FastLine TailEvaluation

variable {P : Type} {p : ℕ} (e : Fin p ≃ P)

def degreeScan (i : ℕ) : Counted (List {a : Finset P // a.card = i}) :=
  let xs := (maskScan p).value.map e.finsetCongr
  ⟨xs.filterMap (fun a => if h : a.card = i then some ⟨a,h⟩ else none),cutoffCost p⟩

theorem degreeScan_spec (i : ℕ) :
    (degreeScan e i).value = degreeRows e i ∧
    (degreeScan e i).work ≤ (1+2^p)*(12*(p+1)^2) := by
  simp only [degreeScan,maskScan_eq]
  exact ⟨rfl,cutoffCost_le p⟩

def degreeBudget (L : ℕ) := (10*L+1)*((1+2^(10*L))*(12*(10*L+1)^2))

def degreeTables (k : ℕ) :=
  Counted.scan (List.finRange (min p k+1)) fun i =>
    (fun xs => xs.map Subtype.val) <$> degreeScan e i.val

theorem degreeTables_spec (k : ℕ) :
    (degreeTables e k).value = (List.finRange (min p k+1)).map
      (fun i => (degreeRows e i.val).map Subtype.val) ∧
    (degreeTables e k).work ≤ (p+1)*((1+2^p)*(12*(p+1)^2)) := by
  unfold degreeTables
  constructor
  · simp only [Counted.scan_value,Counted.map_value,(degreeScan_spec _ _).1]
  · apply le_trans (Counted.scan_work_le _ _ _ (fun i _ => (degreeScan_spec e i.val).2))
    rw [List.length_finRange]
    exact Nat.mul_le_mul_right _ (Nat.succ_le_succ (min_le_left _ _))

theorem degreeBudget_le {m L : ℕ} (hm : 4 ≤ m) (hl : L = Nat.clog 2 (m+2)) (h : L ≤ m) :
    degreeBudget L ≤ m^33 := by
  have ht : 1+2^(10*L) ≤ m^22 := by
    have := sectionDimension hm hl
    rw [pow_succ] at this
    omega
  have hp : 10*L+1 ≤ m^3 := by
    have := Nat.mul_le_mul_right m (Nat.pow_le_pow_left hm 2)
    rw [pow_succ]
    omega
  have hc : 12 ≤ m^2 := (by decide : 12 ≤ 4^2).trans (Nat.pow_le_pow_left hm _)
  apply (Nat.mul_le_mul hp (Nat.mul_le_mul ht
    (Nat.mul_le_mul hc (Nat.pow_le_pow_left hp 2)))).trans_eq
  rw [← pow_mul,← pow_add,← pow_add,← pow_add]

end QLDPCEncoding.AdditiveFFT
