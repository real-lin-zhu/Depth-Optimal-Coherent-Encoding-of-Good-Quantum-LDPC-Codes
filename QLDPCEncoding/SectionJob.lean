import QLDPCEncoding.MaskedSection
import Mathlib.Tactic.Linarith

namespace QLDPCEncoding.AdditiveFFT
open BinaryKernelElimination

/-- One application of the ordered section algorithm to an active suffix
mask. The output includes every column, including unused zero columns. -/
structure SectionJob where
  rows : ℕ
  cols : ℕ
  matrix : Matrix (Fin rows) (Fin cols) Bit
  active : Fin rows → Bool

def SectionJob.compute (j : SectionJob) :=
  sectionColumns j.matrix j.active

def SectionJob.Fits (j : SectionJob) (L : ℕ) : Prop :=
  j.cols + j.rows ≤ 2^(10*L+1)

theorem sectionBudget (a b d : ℕ) (ha : a ≤ d) (hb : b+1 ≤ d) :
    a*solveBudget a b ≤ 20*d^4 := by
  have hd : 1 ≤ d := by omega
  have hd2 : d ≤ d*d := Nat.le_mul_of_pos_left _ hd
  have hd3 : d*d ≤ d*d*d := Nat.le_mul_of_pos_right _ hd
  have hr : rowBudget (b+1) ≤ 14*d*d := by
    have h : rowBudget (b+1) ≤ rowBudget d := by unfold rowBudget; gcongr
    apply h.trans
    unfold rowBudget
    nlinarith only [hd2]
  have hs : solveBudget a b ≤ 20*d^3 := by
    unfold solveBudget
    have h : a*rowBudget (b+1) ≤ d*(14*d*d) := Nat.mul_le_mul ha hr
    nlinarith only [h,hd2,hd3,hb,Nat.mul_le_mul ha hb,Nat.mul_le_mul hb hb]
  exact (Nat.mul_le_mul ha hs).trans_eq (by ring)

end QLDPCEncoding.AdditiveFFT
