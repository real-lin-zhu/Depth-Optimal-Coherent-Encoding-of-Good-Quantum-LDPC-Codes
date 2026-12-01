import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Ring

/-!
# Complete binary trees for copy and XOR circuits

Each signal address consists of its level and its horizontal position.
The leaf intervals of the two children partition the parent's interval.
-/

namespace QLDPCEncoding

abbrev BinaryCircuitTree (height : ℕ) := Σ level : Fin (height + 1), Fin (2 ^ level.val)

namespace BinaryCircuitTree

variable {height : ℕ}

def root (height : ℕ) : BinaryCircuitTree height :=
  ⟨⟨0, Nat.zero_lt_succ height⟩, ⟨0, Nat.zero_lt_succ 0⟩⟩

def leaf (height : ℕ) (i : Fin (2 ^ height)) : BinaryCircuitTree height :=
  ⟨⟨height, Nat.lt_succ_self height⟩, i⟩

theorem ext_of_values {u v : BinaryCircuitTree height} (h1 : u.1.val = v.1.val) (h2 : u.2.val = v.2.val) : u = v := by
  rcases u with ⟨i, x⟩
  rcases v with ⟨j, y⟩
  have hij : i = j := Fin.ext h1
  subst j
  have hxy : x = y := Fin.ext h2
  subst y
  rfl

theorem eq_root_of_level_zero (u : BinaryCircuitTree height) (h : u.1.val = 0) : u = root height := by
  apply ext_of_values h
  change u.2.val = 0
  have hu := u.2.isLt
  simpa only [h, pow_zero, Nat.lt_one_iff] using hu

def child (u : BinaryCircuitTree height) (hu : u.1.val < height) (b : Bool) : BinaryCircuitTree height :=
  ⟨⟨u.1.val + 1, by omega⟩, ⟨2 * u.2.val + b.toNat, by
    have hi := u.2.isLt
    change 2 * u.2.val + b.toNat < 2 ^ (u.1.val + 1)
    rw [pow_succ]
    cases b <;> simp only [Bool.toNat_false, Bool.toNat_true] <;> omega⟩⟩

def parent (u : BinaryCircuitTree height) (hu : 0 < u.1.val) : BinaryCircuitTree height :=
  ⟨⟨u.1.val - 1, by have h := u.1.isLt; omega⟩, ⟨u.2.val / 2, by
    have hPow : 2 ^ u.1.val = 2 ^ (u.1.val - 1) * 2 :=
      (congrArg (2 ^ ·) (show u.1.val = (u.1.val - 1) + 1 by omega)).trans (pow_succ _ _)
    have hi : u.2.val < 2 ^ (u.1.val - 1) * 2 := lt_of_lt_of_eq u.2.isLt hPow
    change u.2.val / 2 < 2 ^ (u.1.val - 1)
    omega⟩⟩

theorem child_level (u : BinaryCircuitTree height) (hu : u.1.val < height) (b : Bool) :
    (child u hu b).1.val = u.1.val + 1 := rfl

theorem child_index (u : BinaryCircuitTree height) (hu : u.1.val < height) (b : Bool) :
    (child u hu b).2.val = 2 * u.2.val + b.toNat := rfl

theorem parent_level (u : BinaryCircuitTree height) (hu : 0 < u.1.val) :
    (parent u hu).1.val = u.1.val - 1 := rfl

theorem parent_index (u : BinaryCircuitTree height) (hu : 0 < u.1.val) :
    (parent u hu).2.val = u.2.val / 2 := rfl

theorem parent_child (u : BinaryCircuitTree height) (hu : u.1.val < height) (b : Bool) :
    parent (child u hu b) (by rw [child_level]; omega) = u := by
  apply ext_of_values
  · simp only [parent_level, child_level, Nat.add_sub_cancel]
  · cases b <;> simp only [parent_index, child_index, Bool.toNat_false, Bool.toNat_true] <;> omega

theorem exists_child_of_parent (u : BinaryCircuitTree height) (hu : 0 < u.1.val) :
    ∃ b : Bool, child (parent u hu) (by rw [parent_level]; have _h := u.1.isLt; omega) b = u := by
  by_cases h : u.2.val % 2 = 0
  · refine ⟨false, ext_of_values ?_ ?_⟩
    · simp only [child_level, parent_level]; omega
    · simp only [child_index, parent_index, Bool.toNat_false]; omega
  · refine ⟨true, ext_of_values ?_ ?_⟩
    · simp only [child_level, parent_level]; omega
    · simp only [child_index, parent_index, Bool.toNat_true]; omega

theorem child_false_ne_true (u : BinaryCircuitTree height) (hu : u.1.val < height) :
    child u hu false ≠ child u hu true := by
  intro h
  have hi := congrArg (fun v : BinaryCircuitTree height => v.2.val) h
  simp only [child_index, Bool.toNat_false, Bool.toNat_true] at hi
  omega

theorem eq_leaf_of_level_top (u : BinaryCircuitTree height) (hu : u.1.val = height) :
    ∃ i : Fin (2 ^ height), u = leaf height i := by
  have hi : u.2.val < 2 ^ height := by simpa only [← hu] using u.2.isLt
  exact ⟨⟨u.2.val, hi⟩, ext_of_values hu rfl⟩

/-- The contiguous set of leaf addresses below a node. -/
def leafInterval (u : BinaryCircuitTree height) : Finset ℕ :=
  Finset.Ico (u.2.val * 2 ^ (height - u.1.val)) ((u.2.val + 1) * 2 ^ (height - u.1.val))

theorem leafInterval_root (height : ℕ) : leafInterval (root height) = Finset.range (2 ^ height) := by
  change Finset.Ico (0 * 2 ^ (height - 0)) ((0 + 1) * 2 ^ (height - 0)) = _
  simp

theorem leafInterval_top (u : BinaryCircuitTree height) (hu : u.1.val = height) :
    leafInterval u = {u.2.val} := by
  simp [leafInterval, hu]

theorem sum_leafInterval_children {R : Type*} [AddCommMonoid R] (f : ℕ → R)
    (u : BinaryCircuitTree height) (hu : u.1.val < height) :
    (∑ k ∈ leafInterval u, f k) =
      (∑ k ∈ leafInterval (child u hu false), f k) + ∑ k ∈ leafInterval (child u hu true), f k := by
  let cap := 2 ^ (height - (u.1.val + 1))
  let x := u.2.val
  have hPow : 2 ^ (height - u.1.val) = cap * 2 :=
    (congrArg (2 ^ ·) (show height - u.1.val = height - (u.1.val + 1) + 1 by omega)).trans (pow_succ _ _)
  simp only [leafInterval, child_level, child_index, Bool.toNat_false, Bool.toNat_true, add_zero, hPow]
  change (∑ k ∈ Finset.Ico (x * (cap * 2)) ((x + 1) * (cap * 2)), f k) =
    (∑ k ∈ Finset.Ico (2 * x * cap) ((2 * x + 1) * cap), f k) +
      ∑ k ∈ Finset.Ico ((2 * x + 1) * cap) ((2 * x + 1 + 1) * cap), f k
  rw [show x * (cap * 2) = 2 * x * cap by ring,
    show (x + 1) * (cap * 2) = (2 * x + 1 + 1) * cap by ring]
  exact (Finset.sum_Ico_consecutive f (Nat.mul_le_mul_right _ (Nat.le_succ _))
    (Nat.mul_le_mul_right _ (Nat.le_succ _))).symm

theorem card_add_one (height : ℕ) : Fintype.card (BinaryCircuitTree height) + 1 = 2 ^ (height + 1) := by
  rw [Fintype.card_sigma]
  simp only [Fintype.card_fin]
  induction height with
  | zero => decide
  | succ h ih =>
    rw [Fin.sum_univ_castSucc, pow_succ, Fin.val_last]
    simp only [Fin.val_castSucc]
    omega

/-- Padding to a complete tree keeps a linear bound even with empty
rows and isolated inputs. -/
theorem padded_card_le (n : ℕ) : Fintype.card (BinaryCircuitTree (Nat.clog 2 (n + 1))) ≤ 4 * (n + 1) := by
  let h := Nat.clog 2 (n + 1)
  have hp : 2 ^ h ≤ 2 * (n + 1) := by
    by_cases hz : h = 0
    · rw [hz, pow_zero]
      omega
    · have hs : Nat.clog 2 (n + 1) - 1 < Nat.clog 2 (n + 1) := by change h - 1 < h; omega
      have hn : 2 ^ (h - 1) < n + 1 := (Nat.lt_clog_iff_pow_lt (by decide)).mp hs
      have he : h = (h - 1) + 1 := by omega
      conv_lhs => rw [he, pow_succ]
      omega
  have hCard := card_add_one h
  change Fintype.card (BinaryCircuitTree h) ≤ 4 * (n + 1)
  rw [pow_succ] at hCard
  omega

end BinaryCircuitTree

end QLDPCEncoding
