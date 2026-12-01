import QLDPCEncoding.BinaryCircuitTree
import QLDPCEncoding.CoreSparsity
import QLDPCEncoding.XorSignalCut
import Mathlib.Tactic.FinCases

/-!
# Bounded-fan-out XOR circuits for sparse matrices

Each column has a copying tree and each row has an XOR tree. A nonzero
matrix entry connects one leaf of each tree. Padding leaves have no
dependencies on the other tree.
-/

namespace QLDPCEncoding.SparseXorCircuit

open QEC.Coding

noncomputable section

variable {I J : Type} [Fintype I] [Fintype J]
  (M : Matrix J I Bit)

abbrev RowSupport (j : J) := {i : I // M j i ≠ 0}

abbrev ColumnSupport (i : I) := {j : J // M j i ≠ 0}

abbrev Entry := {p : J × I // M p.1 p.2 ≠ 0}

def rowHeight (j : J) : ℕ := Nat.clog 2 (Fintype.card (RowSupport M j) + 1)

def columnHeight (i : I) : ℕ := Nat.clog 2 (Fintype.card (ColumnSupport M i) + 1)

omit [Fintype J] in
theorem rowSupport_card (j : J) : Fintype.card (RowSupport M j) = HammingWeight (M.row j) := by
  classical
  rw [Fintype.card_subtype, HammingWeight]
  rfl

omit [Fintype I] in
theorem columnSupport_card (i : I) : Fintype.card (ColumnSupport M i) = HammingWeight (M.col i) := by
  classical
  rw [Fintype.card_subtype, HammingWeight]
  rfl

theorem card_entries_eq_rowSum : Fintype.card (Entry M) = ∑ j, Fintype.card (RowSupport M j) := by
  simp only [Fintype.card_subtype, Finset.card_filter, Fintype.sum_prod_type]

theorem card_entries_eq_columnSum : Fintype.card (Entry M) = ∑ i, Fintype.card (ColumnSupport M i) := by
  let e : Entry M ≃ (Σ i : I, ColumnSupport M i) :=
    ⟨fun p => ⟨p.1.2, ⟨p.1.1, p.2⟩⟩, fun p => ⟨(p.2.1, p.1), p.2.2⟩, fun _ => rfl, fun _ => rfl⟩
  rw [Fintype.card_congr e, Fintype.card_sigma]

open scoped Classical

theorem rowHeight_le {eta : ℕ} (hM : MatrixWeightBound M eta) (j : J) : rowHeight M j ≤ Nat.clog 2 (eta + 1) := by
  unfold rowHeight
  rw [rowSupport_card]
  exact Nat.clog_mono_right 2 (Nat.succ_le_succ (hM.1 j))

theorem columnHeight_le {eta : ℕ} (hM : MatrixWeightBound M eta) (i : I) : columnHeight M i ≤ Nat.clog 2 (eta + 1) := by
  unfold columnHeight
  rw [columnSupport_card]
  exact Nat.clog_mono_right 2 (Nat.succ_le_succ (hM.2 i))

abbrev ColumnNode := Σ i : I, BinaryCircuitTree (columnHeight M i)

abbrev RowNode := Σ j : J, BinaryCircuitTree (rowHeight M j)

abbrev Node := ColumnNode M ⊕ RowNode M

private def padLeafIndex {n : ℕ} (k : Fin n) : Fin (2 ^ Nat.clog 2 (n + 1)) :=
  Fin.castLE ((Nat.le_succ n).trans (Nat.le_pow_clog (by decide : 1 < 2) (n + 1))) k

def input : I ↪ Node M where
  toFun i := .inl ⟨i, BinaryCircuitTree.root _⟩
  inj' _ _ h := congrArg Sigma.fst (Sum.inl.inj h)

def output : J ↪ Node M where
  toFun j := .inr ⟨j, BinaryCircuitTree.root _⟩
  inj' _ _ h := congrArg Sigma.fst (Sum.inr.inj h)

def columnLeaf (p : Entry M) : ColumnNode M :=
  ⟨p.1.2, BinaryCircuitTree.leaf _ (padLeafIndex (Fintype.equivFin (ColumnSupport M p.1.2) ⟨p.1.1, p.2⟩))⟩

def rowLeaf (p : Entry M) : RowNode M :=
  ⟨p.1.1, BinaryCircuitTree.leaf _ (padLeafIndex (Fintype.equivFin (RowSupport M p.1.1) ⟨p.1.2, p.2⟩))⟩

private def entryAt (j : J) (k : Fin (Fintype.card (RowSupport M j))) : Entry M :=
  let col := (Fintype.equivFin (RowSupport M j)).symm k
  ⟨(j, col.1), col.2⟩

def dependency : Node M → Finset (Node M)
  | .inl ⟨i, v⟩ =>
    if h : 0 < v.1.val then {.inl ⟨i, BinaryCircuitTree.parent v h⟩} else ∅
  | .inr ⟨j, v⟩ =>
    if h : v.1.val < rowHeight M j then
      {.inr ⟨j, BinaryCircuitTree.child v h false⟩, .inr ⟨j, BinaryCircuitTree.child v h true⟩}
    else if hk : v.2.val < Fintype.card (RowSupport M j) then
      {.inl (columnLeaf M (entryAt M j ⟨v.2.val, hk⟩))}
    else ∅

def level (eta : ℕ) : Node M → ℕ
  | .inl ⟨_, v⟩ => v.1.val
  | .inr ⟨j, v⟩ => Nat.clog 2 (eta + 1) + 1 + (rowHeight M j - v.1.val)

def value : Node M → (Bits I →ₗ[Bit] Bit)
  | .inl ⟨i, _⟩ => LinearMap.proj i
  | .inr ⟨j, v⟩ => ∑ k ∈ BinaryCircuitTree.leafInterval v,
    if hk : k < Fintype.card (RowSupport M j) then LinearMap.proj (entryAt M j ⟨k, hk⟩).1.2 else 0

theorem dependency_card_le_two (v : Node M) : (dependency M v).card ≤ 2 := by
  rcases v with ⟨i, v⟩ | ⟨j, v⟩
  · simp only [dependency]
    split <;> simp
  · simp only [dependency]
    split
    · exact Finset.card_le_two
    · split <;> simp

theorem earlier {eta : ℕ} (hM : MatrixWeightBound M eta) (v u : Node M) (hu : u ∈ dependency M v) :
    level M eta u < level M eta v := by
  rcases v with ⟨i, v⟩ | ⟨j, v⟩
  · by_cases h : 0 < v.1.val
    · simp only [dependency, dif_pos h, Finset.mem_singleton] at hu
      subst u
      simp only [level, BinaryCircuitTree.parent_level]
      omega
    · simp [dependency, h] at hu
  · by_cases h : v.1.val < rowHeight M j
    · simp only [dependency, dif_pos h, Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with rfl | rfl <;> simp only [level, BinaryCircuitTree.child_level] <;> omega
    · by_cases hk : v.2.val < Fintype.card (RowSupport M j)
      · simp only [dependency, dif_neg h, dif_pos hk, Finset.mem_singleton] at hu
        subst u
        have hc := columnHeight_le M hM (entryAt M j ⟨v.2.val, hk⟩).1.2
        change columnHeight M (entryAt M j ⟨v.2.val, hk⟩).1.2 < Nat.clog 2 (eta + 1) + 1 + (rowHeight M j - v.1.val)
        omega
      · simp only [dependency, dif_neg h, dif_neg hk, Finset.notMem_empty] at hu

private theorem gate_value (v : Node M) (hv : v ∉ Set.range (input M)) :
    value M v = ∑ u ∈ dependency M v, value M u := by
  rcases v with ⟨i, v⟩ | ⟨j, v⟩
  · have h : 0 < v.1.val := by
      by_contra! hz
      refine hv ⟨i, ?_⟩
      have hroot := BinaryCircuitTree.eq_root_of_level_zero v (by omega)
      exact congrArg (fun w : BinaryCircuitTree (columnHeight M i) => (Sum.inl ⟨i, w⟩ : Node M)) hroot.symm
    simp [dependency, h, value]
  · by_cases h : v.1.val < rowHeight M j
    · let left : Node M := .inr ⟨j, BinaryCircuitTree.child v h false⟩
      let right : Node M := .inr ⟨j, BinaryCircuitTree.child v h true⟩
      have hne : left ≠ right := by
        intro he
        have hi := congrArg (fun p : RowNode M => p.2.2.val) (Sum.inr.inj he)
        change (BinaryCircuitTree.child v h false).2.val = (BinaryCircuitTree.child v h true).2.val at hi
        simp only [BinaryCircuitTree.child_index, Bool.toNat_false, Bool.toNat_true] at hi
        omega
      rw [dependency, dif_pos h]
      change _ = ∑ u ∈ ({left, right} : Finset (Node M)), value M u
      rw [Finset.sum_insert (by simpa only [Finset.mem_singleton] using hne), Finset.sum_singleton]
      exact BinaryCircuitTree.sum_leafInterval_children _ v h
    · have hv : v.1.val = rowHeight M j := by have htop := v.1.isLt; omega
      by_cases hk : v.2.val < Fintype.card (RowSupport M j)
      · simp only [dependency, dif_neg h, dif_pos hk, Finset.sum_singleton, value, BinaryCircuitTree.leafInterval_top v hv, columnLeaf]
      · simp only [dependency, dif_neg h, dif_neg hk, Finset.sum_empty, value, BinaryCircuitTree.leafInterval_top v hv, Finset.sum_singleton]

/-- The circuit computed by the copying and summation trees. -/
def circuit {eta : ℕ} (hM : MatrixWeightBound M eta) : XorSignalCircuit I J (Node M) where
  input := input M
  output := output M
  dependency := dependency M
  level := level M eta
  earlier := earlier M hM
  fanin := dependency_card_le_two M
  value := value M
  input_value _ := rfl
  gate_value := gate_value M

@[simp] theorem outputMap_circuit {eta : ℕ} (hM : MatrixWeightBound M eta) :
    (circuit M hM).outputMap = M.mulVecLin := by
  apply LinearMap.ext
  intro x
  funext j
  let d := rowHeight M j
  let n := Fintype.card (RowSupport M j)
  let e := Fintype.equivFin (RowSupport M j)
  let f (k : ℕ) : Bit := if h : k < n then x (e.symm ⟨k, h⟩).val else 0
  change (∑ k ∈ BinaryCircuitTree.leafInterval (BinaryCircuitTree.root d),
    (if h : k < Fintype.card (RowSupport M j) then LinearMap.proj (entryAt M j ⟨k, h⟩).1.2 else 0 : Bits I →ₗ[Bit] Bit)) x =
    M.mulVec x j
  rw [BinaryCircuitTree.leafInterval_root, LinearMap.sum_apply]
  have hn : n ≤ 2 ^ d := (Nat.le_succ n).trans (Nat.le_pow_clog (by decide : 1 < 2) (n + 1))
  calc
    _ = ∑ k ∈ Finset.range (2 ^ d), f k := by
      apply Finset.sum_congr rfl
      intro k _
      by_cases hk : k < Fintype.card (RowSupport M j)
      · simp only [f, n, e, entryAt, dif_pos hk, LinearMap.proj_apply]
      · simp only [f, n, dif_neg hk, LinearMap.zero_apply]
    _ = ∑ k ∈ Finset.range n, f k := by
      symm
      apply Finset.sum_subset (Finset.range_mono hn)
      intro k _ hk
      simp only [Finset.mem_range] at hk
      simp only [f, dif_neg hk]
    _ = ∑ k : Fin n, x (e.symm k).val := by
      rw [← Fin.sum_univ_eq_sum_range f]
      exact Finset.sum_congr rfl (fun k _ => dif_pos k.isLt)
    _ = ∑ i : RowSupport M j, x i.val := Equiv.sum_comp e.symm (fun i : RowSupport M j => x i.val)
    _ = ∑ i ∈ Finset.univ.filter (fun i => M j i ≠ 0), x i := by
      symm
      exact Finset.sum_subtype _ (fun i => by simp only [Finset.mem_filter, Finset.mem_univ, true_and]) x
    _ = M.mulVec x j := by
      rw [Finset.sum_filter]
      change (∑ i, if M j i ≠ 0 then x i else 0) = ∑ i, M j i * x i
      apply Finset.sum_congr rfl
      intro i _
      by_cases hi : M j i = 0
      · simp [hi]
      · have hi' : M j i = 1 := by
          generalize he : M j i = a at hi ⊢
          fin_cases a
          · exact (hi rfl).elim
          · rfl
        rw [if_pos hi, hi', one_mul]

/-- The count includes input vertices, output vertices and copies. -/
theorem card_node_le : Fintype.card (Node M) ≤
    4 * (Fintype.card I + Fintype.card J + 2 * Fintype.card (Entry M)) := by
  rw [Fintype.card_sum, Fintype.card_sigma, Fintype.card_sigma]
  calc
    _ ≤ (∑ i : I, 4 * (Fintype.card (ColumnSupport M i) + 1)) +
        ∑ j : J, 4 * (Fintype.card (RowSupport M j) + 1) :=
      Nat.add_le_add (Finset.sum_le_sum (fun i _ => BinaryCircuitTree.padded_card_le _))
        (Finset.sum_le_sum (fun j _ => BinaryCircuitTree.padded_card_le _))
    _ = _ := by
      simp only [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Nat.cast_id, mul_one,
        ← card_entries_eq_columnSum M, ← card_entries_eq_rowSum M]
      ring

theorem card_entries_le {eta : ℕ} (hM : MatrixWeightBound M eta) :
    Fintype.card (Entry M) ≤ Fintype.card J * eta := by
  rw [card_entries_eq_rowSum]
  calc
    _ ≤ ∑ _ : J, eta := Finset.sum_le_sum (fun j _ => (rowSupport_card M j).le.trans (hM.1 j))
    _ = _ := by simp

theorem level_le {eta : ℕ} (hM : MatrixWeightBound M eta) (v : Node M) :
    (circuit M hM).level v ≤ 2 * Nat.clog 2 (eta + 1) + 1 := by
  rcases v with ⟨i, v⟩ | ⟨j, v⟩
  · have hv := v.1.isLt
    have hi := columnHeight_le M hM i
    change v.1.val ≤ 2 * Nat.clog 2 (eta + 1) + 1
    omega
  · have hj := rowHeight_le M hM j
    change Nat.clog 2 (eta + 1) + 1 + (rowHeight M j - v.1.val) ≤ _
    omega

omit [Fintype I] in
private theorem columnLeaf_injective : Function.Injective (columnLeaf M) := by
  intro p q he
  rcases p with ⟨⟨j, i⟩, hj⟩
  rcases q with ⟨⟨k, l⟩, hk⟩
  have hi : i = l := congrArg Sigma.fst he
  subst l
  have hslot := congrArg (fun w : ColumnNode M => w.2.2.val) he
  let e := Fintype.equivFin (ColumnSupport M i)
  have hfin : e ⟨j, hj⟩ = e ⟨k, hk⟩ := Fin.ext hslot
  have hrow : j = k := congrArg Subtype.val (e.injective hfin)
  subst k
  rfl

private theorem copy_used_in_copy {p q : ColumnNode M} (h : Sum.inl p ∈ dependency M (Sum.inl q)) :
    ∃ pos : 0 < q.2.1.val, p = ⟨q.1, BinaryCircuitTree.parent q.2 pos⟩ := by
  rcases q with ⟨j, v⟩
  by_cases hv : 0 < v.1.val
  · refine ⟨hv, Sum.inl.inj (β := RowNode M) ?_⟩
    simpa only [dependency, dif_pos hv, Finset.mem_singleton] using h
  · simp [dependency, hv] at h

private theorem copy_used_in_row {p : ColumnNode M} {q : RowNode M}
    (h : Sum.inl p ∈ dependency M (Sum.inr q)) :
    ∃ e : Entry M, p = columnLeaf M e ∧ q = rowLeaf M e := by
  rcases q with ⟨j, v⟩
  by_cases hv : v.1.val < rowHeight M j
  · simp [dependency, hv] at h
  · by_cases hk : v.2.val < Fintype.card (RowSupport M j)
    · let k : Fin (Fintype.card (RowSupport M j)) := ⟨v.2.val, hk⟩
      let e := entryAt M j k
      refine ⟨e, Sum.inl.inj (β := RowNode M) ?_, ?_⟩
      · simpa only [dependency, dif_neg hv, dif_pos hk, Finset.mem_singleton] using h
      · change (Sigma.mk j v : RowNode M) =
          ⟨j, BinaryCircuitTree.leaf _ (padLeafIndex
            (Fintype.equivFin (RowSupport M j) ((Fintype.equivFin (RowSupport M j)).symm k)))⟩
        rw [Equiv.apply_symm_apply]
        apply congrArg (fun w : BinaryCircuitTree (rowHeight M j) => (Sigma.mk j w : RowNode M))
        refine BinaryCircuitTree.ext_of_values ?_ ?_
        · change v.1.val = rowHeight M j
          have hv' := v.1.isLt
          omega
        · rfl
    · simp only [dependency, dif_neg hv, dif_neg hk, Finset.notMem_empty] at h

private theorem row_unused_in_copy {p : RowNode M} {q : ColumnNode M} :
    Sum.inr p ∉ dependency M (Sum.inl q) := by
  rcases q with ⟨j, v⟩
  by_cases h : 0 < v.1.val <;> simp [dependency, h]

private theorem row_used_in_row {p q : RowNode M} (h : Sum.inr p ∈ dependency M (Sum.inr q)) :
    ∃ pos : 0 < p.2.1.val, q = ⟨p.1, BinaryCircuitTree.parent p.2 pos⟩ := by
  rcases q with ⟨j, v⟩
  by_cases hv : v.1.val < rowHeight M j
  · simp only [dependency, dif_pos hv, Finset.mem_insert, Finset.mem_singleton, Sum.inr.injEq] at h
    have hchild : ∃ b : Bool, p = ⟨j, BinaryCircuitTree.child v hv b⟩ :=
      h.elim (fun h => ⟨false, h⟩) (fun h => ⟨true, h⟩)
    obtain ⟨b, rfl⟩ := hchild
    refine ⟨by rw [BinaryCircuitTree.child_level]; omega, ?_⟩
    rw [BinaryCircuitTree.parent_child]
  · by_cases hk : v.2.val < Fintype.card (RowSupport M j)
    · simp only [dependency, dif_neg hv, dif_pos hk, Finset.mem_singleton, Sum.inr_ne_inl] at h
    · simp only [dependency, dif_neg hv, dif_neg hk, Finset.notMem_empty] at h

private theorem copy_used_in_copy_level {p q : ColumnNode M} (h : Sum.inl p ∈ dependency M (Sum.inl q)) :
    p.2.1.val < columnHeight M p.1 := by
  obtain ⟨pos, rfl⟩ := copy_used_in_copy M h
  change (BinaryCircuitTree.parent q.2 pos).1.val < columnHeight M q.1
  rw [BinaryCircuitTree.parent_level]
  have hq := q.2.1.isLt
  omega

private theorem copy_used_in_row_level {p : ColumnNode M} {q : RowNode M}
    (h : Sum.inl p ∈ dependency M (Sum.inr q)) : p.2.1.val = columnHeight M p.1 := by
  obtain ⟨e, rfl, _⟩ := copy_used_in_row M h
  rfl

/-- A signal is copied at most twice inside the circuit. An output root
has no consumers in its own circuit. -/
theorem dependency_fanout_le_two (u : Node M) :
    ((Finset.univ : Finset (Node M)).filter fun v => u ∈ dependency M v).card ≤ 2 := by
  rcases u with ⟨i, u⟩ | p
  · by_cases hu : u.1.val < columnHeight M i
    · let left : Node M := .inl ⟨i, BinaryCircuitTree.child u hu false⟩
      let right : Node M := .inl ⟨i, BinaryCircuitTree.child u hu true⟩
      refine (Finset.card_le_card ?_).trans (Finset.card_le_two (a := left) (b := right))
      intro v hv
      have hd := (Finset.mem_filter.mp hv).2
      rcases v with ⟨j, v⟩ | q
      · obtain ⟨pos, he⟩ := copy_used_in_copy M hd
        have hi : i = j := congrArg Sigma.fst he
        subst j
        have hp : u = BinaryCircuitTree.parent v pos := BinaryCircuitTree.ext_of_values
          (congrArg (fun w : ColumnNode M => w.2.1.val) he)
          (congrArg (fun w : ColumnNode M => w.2.2.val) he)
        obtain ⟨b, hb⟩ := BinaryCircuitTree.exists_child_of_parent v pos
        have hchild : BinaryCircuitTree.child u hu b = v := by
          subst u
          exact hb
        let place (w : BinaryCircuitTree (columnHeight M i)) : Node M := .inl ⟨i, w⟩
        cases b
        · exact Finset.mem_insert.mpr (.inl (congrArg place hchild.symm))
        · exact Finset.mem_insert.mpr (.inr (Finset.mem_singleton.mpr (congrArg place hchild.symm)))
      · exact (hu.ne (copy_used_in_row_level M hd)).elim
    · have hOne : ((Finset.univ : Finset (Node M)).filter fun v => Sum.inl ⟨i, u⟩ ∈ dependency M v).card ≤ 1 := by
        apply Finset.card_le_one_iff.mpr
        intro v w hv hw
        have hdv := (Finset.mem_filter.mp hv).2
        have hdw := (Finset.mem_filter.mp hw).2
        rcases v with p | q
        · exact (hu (copy_used_in_copy_level M hdv)).elim
        rcases w with p | r
        · exact (hu (copy_used_in_copy_level M hdw)).elim
        obtain ⟨e, he, rfl⟩ := copy_used_in_row M hdv
        obtain ⟨f, hf, rfl⟩ := copy_used_in_row M hdw
        rw [(columnLeaf_injective M) (he.symm.trans hf)]
      exact hOne.trans (by decide)
  · have hOne : ((Finset.univ : Finset (Node M)).filter fun v => Sum.inr p ∈ dependency M v).card ≤ 1 := by
      apply Finset.card_le_one_iff.mpr
      intro v w hv hw
      have hdv := (Finset.mem_filter.mp hv).2
      have hdw := (Finset.mem_filter.mp hw).2
      rcases v with q | q
      · exact (row_unused_in_copy M hdv).elim
      rcases w with r | r
      · exact (row_unused_in_copy M hdw).elim
      obtain ⟨_, rfl⟩ := row_used_in_row M hdv
      obtain ⟨_, rfl⟩ := row_used_in_row M hdw
      rfl
    exact hOne.trans (by decide)

/-- The consumers fit in a set of at most two signals. -/
theorem exists_consumer_set (u : Node M) :
    ∃ wire : Finset (Node M), wire.card ≤ 2 ∧ ∀ v, u ∈ dependency M v → v ∈ wire :=
  ⟨Finset.univ.filter (fun v => u ∈ dependency M v), dependency_fanout_le_two M u,
    fun v hv => Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv⟩⟩

theorem output_unused (j : J) (v : Node M) : output M j ∉ dependency M v := by
  rcases v with p | q
  · exact row_unused_in_copy M
  · intro h
    obtain ⟨hpos, _⟩ := row_used_in_row M h
    change 0 < 0 at hpos
    omega

end

end QLDPCEncoding.SparseXorCircuit
