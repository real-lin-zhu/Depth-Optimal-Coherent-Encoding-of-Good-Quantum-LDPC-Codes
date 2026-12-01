import QLDPCEncoding.IndexedEntries
import QLDPCEncoding.ListTraversalWork
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Nat.Size
import Mathlib.Tactic.Linarith

/-!
# Binary control for indexed reads and enumeration

The range tests and cursor updates operate on binary words. Erased proofs
justify the conversions to finite indices and the bound on the enumerator.
-/

namespace QLDPCEncoding.BinaryWordWork

variable {w : ℕ}

theorem ordinalWidth_sq_le (n : ℕ) : (Nat.clog 2 (n + 1) + 1) ^ 2 ≤ indexWorkBound n + 1 := by
  unfold indexWorkBound
  omega

theorem ordinalWidth_log_le {c n size : ℕ} (h : 0 < Nat.log 2 n)
    (hs : size ≤ c * n * Nat.log 2 n) :
    Nat.clog 2 (size + 1) ≤ (indexWorkConstant c + 1) * Nat.log 2 n := by
  let L := Nat.log 2 n
  let J := indexWorkConstant c + 1
  have hPower : (Nat.clog 2 (size + 1) + 1) ^ 2 ≤ (J * L) ^ 2 := calc
    _ ≤ indexWorkConstant c * L ^ 2 + L ^ 2 :=
      (ordinalWidth_sq_le size).trans (Nat.add_le_add (indexWorkBound_block h hs) (Nat.pow_pos h))
    _ = J * L ^ 2 := by simp only [J, Nat.add_mul, Nat.one_mul]
    _ ≤ J ^ 2 * L ^ 2 := Nat.mul_le_mul_right _ (Nat.le_self_pow (by decide) _)
    _ = _ := (Nat.mul_pow ..).symm
  exact (Nat.le_succ _).trans ((Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp hPower)

/-- Compare a request word with a natural bound, preserving any high request bits. -/
def lessNatWithWork (i : BitVec w) (n : ℕ) : Counted Bool :=
  let measured := ordinalWidthWithWork n
  let width := max w measured.value
  let lhs := copyWordWithWork width i.toNat
  let rhs := copyWordWithWork width n
  let comparison := lessWithWork lhs.value rhs.value
  ⟨comparison.value, measured.work + lhs.work + rhs.work + comparison.work + 4 * (width + 1)⟩

theorem lessNatWithWork_value (i : BitVec w) (n : ℕ) :
    (lessNatWithWork i n).value = decide (i.toNat < n) := by
  let width := max w (Nat.clog 2 (n + 1))
  have hi : i.toNat < 2 ^ width := i.isLt.trans_le (Nat.pow_le_pow_right (by decide) (le_max_left ..))
  have hn : n < 2 ^ width := (Nat.le_pow_clog (by decide : 1 < 2) (n + 1)).trans
    (Nat.pow_le_pow_right (by decide) (le_max_right ..))
  simp only [lessNatWithWork, ordinalWidthWithWork_value, copyWordWithWork_value, lessWithWork_value,
    BitVec.lt_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hn, width]

/-- An upper bound on a packed range test, including one branch after the test. -/
def ordinalReadWork (w n : ℕ) : ℕ := 1600 * (Nat.clog 2 (n + 1) + 1) ^ 2 + 24 * w

theorem ordinalReadWork_mono (w : ℕ) : Monotone (ordinalReadWork w) := by
  intro a b h
  have hw := Nat.clog_mono_right 2 (Nat.add_le_add_right h 1)
  exact Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.add_le_add_right hw 1) 2)) _

theorem ordinalReadWork_log_le (w : ℕ) {c n size : ℕ} (h : 0 < Nat.log 2 n)
    (hs : size ≤ c * n * Nat.log 2 n) :
    ordinalReadWork w size ≤ 40 * (indexWorkConstant c + 1) * (Nat.log 2 n) ^ 2 + 24 * w := by
  have hBudget : ordinalReadWork w size ≤ 40 * (indexWorkBound size + 1) + 24 * w := by
    unfold ordinalReadWork indexWorkBound
    omega
  refine hBudget.trans ?_
  rw [Nat.mul_assoc]
  apply Nat.add_le_add_right
  apply Nat.mul_le_mul_left
  rw [Nat.add_mul, Nat.one_mul]
  exact Nat.add_le_add (indexWorkBound_block h hs) (Nat.pow_pos h)

theorem lessNatWithWork_work_le (i : BitVec w) (n : ℕ) :
    (lessNatWithWork i n).work + 1 ≤ ordinalReadWork w n := by
  let width := (ordinalWidthWithWork n).value
  have hWidth : (ordinalWidthWithWork n).work ≤ 16 * (width + 1) ^ 2 :=
    ordinalWidthWithWork_work_le n
  have hMax : max w width ≤ w + width := max_le (Nat.le_add_right ..) (Nat.le_add_left ..)
  have hLin : width + 1 ≤ (width + 1) ^ 2 := Nat.le_self_pow (by decide) _
  simp only [lessNatWithWork, copyWordWithWork_work, lessWithWork_work, ordinalReadWork]
  rw [← ordinalWidthWithWork_value]
  change _ + 1 ≤ 1600 * (width + 1) ^ 2 + 24 * w
  omega

theorem increment_toNat (i : BitVec w) (hi : i.toNat + 1 < 2 ^ w) :
    (addSub false i 1).value.toNat = i.toNat + 1 := by
  have h₁ : (1 : BitVec w).toNat = 1 :=
    Nat.mod_eq_of_lt ((Nat.le_add_left 1 i.toNat).trans_lt hi)
  have hadd : i.toNat + (1 : BitVec w).toNat < 2 ^ w := by rwa [h₁]
  simp only [addSub_value, Bool.false_eq_true, if_false, BitVec.toNat_add_of_lt hadd, h₁]

theorem lessWithWork_value_toNat (i j : BitVec w) :
    (lessWithWork i j).value = decide (i.toNat < j.toNat) := by
  simp only [lessWithWork_value, BitVec.lt_def]

end QLDPCEncoding.BinaryWordWork

namespace QLDPCEncoding.IndexedEntries

open BinaryWordWork

universe u

variable {A : Type u} {w : ℕ}

/-- Test a packed index and call the entry reader only for an in-range index. -/
def readPacked (out : IndexedEntries A) (i : BitVec w) : Counted (Option A) :=
  let test := lessNatWithWork i out.size
  let result := if h : test.value then
    some <$> out.entry ⟨i.toNat, by simpa only [test, lessNatWithWork_value, decide_eq_true_eq] using h⟩
    else pure none
  ⟨result.value, test.work + 1 + result.work⟩

theorem readPacked_value (out : IndexedEntries A) (i : BitVec w) :
    (out.readPacked i).value = (out.read i.toNat).value := by
  simp only [readPacked, read, lessNatWithWork_value, decide_eq_true_eq]

theorem readPacked_work_le (out : IndexedEntries A) (i : BitVec w) :
    (out.readPacked i).work ≤ ordinalReadWork w out.size + (out.read i.toNat).work := by
  simpa only [readPacked, read, lessNatWithWork_value, decide_eq_true_eq] using
    Nat.add_le_add_right (lessNatWithWork_work_le i out.size) (out.read i.toNat).work

/-- Scan a short list using a packed position and a ripple decrement. -/
def readListPacked : List A → BitVec w → Counted (Option A)
  | [], _ => ⟨none, 1⟩
  | x :: xs, i =>
    let test := lessWithWork 0 i
    if test.value then
      let next := addSub true i 1
      let result := readListPacked xs next.value
      ⟨result.value, test.work + 2 + next.work + result.work⟩
    else ⟨some x, test.work + 2⟩

theorem readListPacked_value (xs : List A) (i : BitVec w) :
    (readListPacked xs i).value = xs[i.toNat]? := by
  induction xs generalizing i with
  | nil => simp [readListPacked]
  | cons x xs ih =>
    have htest : (lessWithWork (0 : BitVec w) i).value = decide (0 < i.toNat) := by
      simpa using lessWithWork_value_toNat (0 : BitVec w) i
    simp only [readListPacked, htest, decide_eq_true_eq]
    by_cases h : 0 < i.toNat
    · rw [if_pos h]
      dsimp only
      rw [ih, decrement_toNat i h]
      obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt h)
      simp [hj]
    · simp [Nat.eq_zero_of_not_pos h]

theorem readListPacked_work_le (xs : List A) (i : BitVec w) :
    (readListPacked xs i).work ≤ (24 * w + 4) * (xs.length + 1) := by
  induction xs generalizing i with
  | nil => simp [readListPacked]
  | cons x xs ih =>
    simp only [readListPacked, List.length_cons]
    rw [Nat.mul_succ]
    split
    · rw [lessWithWork_work, addSub_work]
      dsimp only
      have h := ih (addSub true i 1).value
      omega
    · rw [lessWithWork_work]
      dsimp only
      omega

/-- Emit consecutive entries into a reverse accumulator with a binary cursor. -/
private def listFrom (out : IndexedEntries A) (limit : BitVec w) (hlen : limit.toNat = out.size)
    (cursor : BitVec w) (acc : Counted (List A)) : Counted (List A) :=
  let test := lessWithWork cursor limit
  if h : test.value then
    have hlt : cursor.toNat < limit.toNat := by
      simpa only [test, lessWithWork_value_toNat, decide_eq_true_eq] using h
    let entry := out.entry ⟨cursor.toNat, hlt.trans_eq hlen⟩
    let next := addSub false cursor 1
    listFrom out limit hlen next.value ⟨entry.value :: acc.value, acc.work + test.work + entry.work + next.work + 3⟩
  else ⟨acc.value, acc.work + test.work⟩
termination_by limit.toNat - cursor.toNat
decreasing_by
  have hn := increment_toNat cursor ((Nat.succ_le_of_lt hlt).trans_lt limit.isLt)
  change limit.toNat - (addSub false cursor 1).value.toNat < limit.toNat - cursor.toNat
  rw [hn]
  omega

private theorem listFrom_value (out : IndexedEntries A) (limit : BitVec w) (hlen : limit.toNat = out.size)
    (cursor : BitVec w) (acc : Counted (List A)) :
    (listFrom out limit hlen cursor acc).value = (out.values.drop cursor.toNat).reverse ++ acc.value := by
  rw [listFrom]
  dsimp only
  by_cases h : cursor.toNat < limit.toNat
  · have htest : (lessWithWork cursor limit).value = true := by simp [lessWithWork_value_toNat, h]
    have hnext := increment_toNat cursor ((Nat.succ_le_of_lt h).trans_lt limit.isLt)
    have hi : cursor.toNat < out.values.length := h.trans_eq (hlen.trans (values_length out).symm)
    rw [dif_pos htest, listFrom_value, hnext, ← List.getElem_cons_drop hi]
    simp only [List.reverse_cons, List.append_assoc, List.singleton_append, values, List.getElem_ofFn]
  · have htest : ¬ (lessWithWork cursor limit).value = true := by simp [lessWithWork_value_toNat, h]
    have hi : out.values.length ≤ cursor.toNat := (values_length out).le.trans (hlen.ge.trans (Nat.le_of_not_gt h))
    simp only [dif_neg htest, List.drop_eq_nil_of_le hi, List.reverse_nil, List.nil_append]
termination_by limit.toNat - cursor.toNat
decreasing_by
  rw [hnext]
  omega

private theorem listFrom_work_eq (out : IndexedEntries A) (limit : BitVec w) (hlen : limit.toNat = out.size)
    (cursor : BitVec w) (acc : Counted (List A)) :
    (listFrom out limit hlen cursor acc).work =
      acc.work + ((List.ofFn fun i => (out.entry i).work).drop cursor.toNat).sum +
        (limit.toNat - cursor.toNat) * (24 * w + 4) + (12 * w + 1) := by
  rw [listFrom]
  dsimp only
  by_cases h : cursor.toNat < limit.toNat
  · have htest : (lessWithWork cursor limit).value = true := by simp [lessWithWork_value_toNat, h]
    have hnext := increment_toNat cursor ((Nat.succ_le_of_lt h).trans_lt limit.isLt)
    let i : Fin out.size := ⟨cursor.toNat, h.trans_eq hlen⟩
    let costs := List.ofFn fun j => (out.entry j).work
    have hi : cursor.toNat < costs.length := by
      simpa only [costs, List.length_ofFn] using h.trans_eq hlen
    have hsum : (costs.drop cursor.toNat).sum = (out.entry i).work + (costs.drop (cursor.toNat + 1)).sum := by
      rw [← List.getElem_cons_drop hi]
      simp only [List.sum_cons, costs, List.getElem_ofFn]
      rfl
    rw [dif_pos htest]
    have hstep := listFrom_work_eq out limit hlen (addSub false cursor 1).value
      ⟨(out.entry i).value :: acc.value,
        acc.work + (lessWithWork cursor limit).work + (out.entry i).work + (addSub false cursor 1).work + 3⟩
    refine hstep.trans ?_
    change _ = acc.work + (costs.drop cursor.toNat).sum + (limit.toNat - cursor.toNat) * (24 * w + 4) + _
    have hremain : limit.toNat - cursor.toNat = (limit.toNat - (cursor.toNat + 1)) + 1 := by omega
    rw [hnext, hsum, hremain, Nat.add_mul, Nat.one_mul]
    simp only [lessWithWork_work, addSub_work, costs]
    omega
  · have htest : ¬ (lessWithWork cursor limit).value = true := by simp [lessWithWork_value_toNat, h]
    have hi : (List.ofFn fun j => (out.entry j).work).length ≤ cursor.toNat := by
      simpa only [List.length_ofFn, ← hlen] using Nat.le_of_not_gt h
    simp only [dif_neg htest, lessWithWork_work, Nat.sub_eq_zero_of_le (Nat.le_of_not_gt h), Nat.zero_mul,
      List.drop_eq_nil_of_le hi, List.sum_nil, Nat.add_zero]
termination_by limit.toNat - cursor.toNat
decreasing_by
  rw [hnext]
  omega

private theorem limit_toNat (n : ℕ) : (copyWordWithWork (ordinalWidthWithWork n).value n).value.toNat = n := by
  simp only [copyWordWithWork_value, BitVec.toNat_ofNat, ordinalWidthWithWork_value,
    Nat.mod_eq_of_lt (Nat.le_pow_clog (by decide : 1 < 2) (n + 1))]

/-- List the entries with a binary cursor and a measured pass to restore order. -/
def listWithWork (out : IndexedEntries A) : Counted (List A) :=
  let measured := ordinalWidthWithWork out.size
  let limit := copyWordWithWork measured.value out.size
  let reversed := listFrom out limit.value (limit_toNat out.size) 0 (pure [])
  let result := Counted.reverseWithWork reversed.value
  ⟨result.value, measured.work + limit.work + reversed.work + result.work⟩

theorem listWithWork_value (out : IndexedEntries A) : out.listWithWork.value = out.values := by
  have hzero : (0 : BitVec (ordinalWidthWithWork out.size).value).toNat = 0 := rfl
  simp only [listWithWork, Counted.reverseWithWork_value, listFrom_value, Counted.pure_value, hzero, List.drop_zero,
    List.append_nil, List.reverse_reverse]

/-- The cursor cost is added once to the sum of the actual entry charges. -/
theorem listWithWork_work_le_sum (out : IndexedEntries A) :
    let B := ordinalReadWork 0 out.size
    out.listWithWork.work ≤ (∑ i, (out.entry i).work) + (out.size * B + B) := by
  let measured := ordinalWidthWithWork out.size
  let w := measured.value
  let limit := copyWordWithWork w out.size
  let B := ordinalReadWork 0 out.size
  have hw := ordinalWidthWithWork_work_le out.size
  have hBudget : B = 1600 * (w + 1) ^ 2 := by
    simp only [B, ordinalReadWork, w, measured, ordinalWidthWithWork_value, Nat.mul_zero, Nat.add_zero]
  have hlin : w + 1 ≤ (w + 1) ^ 2 := Nat.le_self_pow (by decide) _
  have hB : 24 * w + 7 ≤ B := by
    rw [hBudget]
    omega
  have hTotal : measured.work + limit.work + (12 * w + 2) ≤ B := by
    simp only [limit, copyWordWithWork_work, hBudget]
    change measured.work ≤ 16 * (w + 1) ^ 2 at hw
    omega
  have hwalk := listFrom_work_eq out limit.value (limit_toNat out.size) 0 (pure [])
  have hzero : (0 : BitVec w).toNat = 0 := rfl
  have hLength : (listFrom out limit.value (limit_toNat out.size) 0 (pure [])).value.length = out.size := by
    simp only [listFrom_value, hzero, List.drop_zero, Counted.pure_value, List.append_nil,
      List.length_reverse, values_length]
  simp only [Counted.pure_work, hzero, List.drop_zero, Nat.sub_zero, Nat.zero_add] at hwalk
  rw [show limit.value.toNat = out.size from limit_toNat out.size, Fin.sum_ofFn] at hwalk
  change measured.work + limit.work + (listFrom out limit.value (limit_toNat out.size) 0 (pure [])).work +
    (Counted.reverseWithWork (listFrom out limit.value (limit_toNat out.size) 0 (pure [])).value).work ≤
      (∑ i, (out.entry i).work) + (out.size * B + B)
  rw [Counted.reverseWithWork_work, hLength, hwalk]
  calc
    _ = (∑ i, (out.entry i).work) + (out.size * (24 * w + 7) +
        (measured.work + limit.work + (12 * w + 2))) := by ring
    _ ≤ _ := Nat.add_le_add_left (Nat.add_le_add (Nat.mul_le_mul_left _ hB) hTotal) _

theorem listWithWork_work_le (out : IndexedEntries A) (K : ℕ) (h : ∀ i, (out.entry i).work ≤ K) :
    let B := ordinalReadWork 0 out.size
    out.listWithWork.work ≤ out.values.length * (K + B) + B := by
  let B := ordinalReadWork 0 out.size
  have hs : (∑ i, (out.entry i).work) ≤ out.size * K := by
    simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, Nat.nsmul_eq_mul] using
      (Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => h i)
  rw [values_length]
  calc
    _ ≤ (∑ i, (out.entry i).work) + (out.size * B + B) := listWithWork_work_le_sum out
    _ ≤ out.size * K + (out.size * B + B) := Nat.add_le_add_right hs _
    _ = _ := by change _ = out.size * (K + B) + B; rw [Nat.mul_add, Nat.add_assoc]

end QLDPCEncoding.IndexedEntries
