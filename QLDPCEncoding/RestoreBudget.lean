import QLDPCEncoding.RestoreVisits
import QLDPCEncoding.BankScale
import QLDPCEncoding.RecordPrice

namespace QLDPCEncoding.AdditiveFFT.EvalTree
open PrefixAllocation FastLine.NumericRows

variable {m L B d b w : ℕ} {D : ℝ} {K : Type} [DecidableEq K]
  {t : K → Task} (trees : ∀ i, EvalTree m L D (t i) B)
  (key : K ↪ ℕ) (num : BatchMemory trees → Fin b)

def BankBatch.restoreVisits {l : List K} (a : BankBatch trees l d) :=
  total (fun i => (a.W i).postBank.order.visits) a.order.items

theorem batchVisits_le {l : List K} (a : BankBatch trees l d) :
    BankBatch.restoreVisits trees a ≤ l.length + 150*B*(BankBatch.run trees key num a w).work := by
  let slots := total (fun i => (a.W i).postBank.order.items.length) a.order.items
  have hs : slots ≤ (BankBatch.run trees key num a w).work := by
    dsimp only [BankBatch.run]
    apply le_trans _ (Nat.le_add_left _ _)
    apply le_trans (Nat.le_add_right slots _)
    exact Nat.le_mul_of_pos_right _ (by positivity)
  apply le_trans _ (Nat.add_le_add_left (Nat.mul_le_mul_left _ hs) _)
  have he : l.length = a.order.items.length := by simpa using congrArg List.length a.exactOrder.symm
  rw [he]
  unfold BankBatch.restoreVisits
  unfold slots total
  induction a.order.items with
  | nil => simp
  | cons i is ih =>
    have h := generatedRestoreVisits (trees i.val) ((cachedTree_eq ..).symm.trans (a.built i))
    unfold WireOrder.size at h
    simp only [List.length_cons,List.map_cons,List.sum_cons,mul_add]
    omega

def BankPlan.restoreVisits : {bs : List (List K)} → BankPlan trees d bs → ℕ
  | _, .nil => 0
  | _, .cons a z => BankBatch.restoreVisits trees a + restoreVisits z

theorem planVisits_le {bs : List (List K)} (z : BankPlan trees d bs) :
    BankPlan.restoreVisits trees z ≤ bs.flatten.length + 150*B*(BankPlan.run trees key num w z).work := by
  induction z with
  | nil => exact Nat.zero_le _
  | cons a z ih =>
    have h := batchVisits_le (w := w) trees key num a
    simp only [BankPlan.restoreVisits,BankPlan.run,Counted.bind_work,Counted.pure_work,
      List.flatten_cons,List.length_append,mul_add,mul_zero]
    omega

theorem restorePrice_le (hm : 4 ≤ m) : recordPrice (bankWidth m) ≤ m^20 := by
  have h : 1+(bankWidth m+1) ≤ 18*m^4 := by
    have := Nat.pow_le_pow_left (by omega : m+1 ≤ 2*m) 4
    rw [mul_pow] at this
    have := Nat.one_le_pow 4 m (by omega)
    unfold bankWidth
    omega
  apply (Nat.mul_le_mul_left 90 (Nat.pow_le_pow_left h 2)).trans
  rw [mul_pow,← pow_mul,← mul_assoc,show m^20 = m^12*m^(4*2) from pow_add m 12 8]
  exact Nat.mul_le_mul_right _ ((by decide : 90*18^2 ≤ 4^12).trans (Nat.pow_le_pow_left hm _))

theorem restoreBudget {bs : List (List K)} (z : BankPlan trees d bs)
    (hm : 4 ≤ m) (hb : B ≤ m) (hr : bs.flatten.length ≤ 2^m)
    (hc : (BankPlan.run trees key num (bankWidth m) z).work ≤ 2^m*m^30) :
    BankPlan.restoreVisits trees z * recordPrice (bankWidth m) ≤ 2^m*m^56 := by
  have hu : 150*B ≤ m^5 := by
    rw [show m^5 = m^4*m from pow_succ m 4]
    exact Nat.mul_le_mul ((by decide : 150 ≤ 4^4).trans (Nat.pow_le_pow_left hm _)) hb
  have he := (planVisits_le trees key num z).trans (Nat.add_le_add hr (Nat.mul_le_mul hu hc))
  rw [mul_left_comm (m^5),← pow_add,show 5+30=35 from rfl] at he
  have hs : BankPlan.restoreVisits trees z ≤ 2^m*m^36 := by
    rw [show m^36 = m^35*m from pow_succ m 35,← mul_assoc]
    have := Nat.le_mul_of_pos_right (2^m) (by positivity : 0 < m^35)
    have := Nat.mul_le_mul_left (2^m*m^35) hm
    omega
  exact (Nat.mul_le_mul hs (restorePrice_le hm)).trans_eq (by rw [mul_assoc,← pow_add])

end QLDPCEncoding.AdditiveFFT.EvalTree
