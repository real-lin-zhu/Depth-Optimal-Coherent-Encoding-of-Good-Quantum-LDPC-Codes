import QLDPCEncoding.Algebra
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# Ordered elimination for binary parity checks

Start with the unit columns. For each check, take the first column with
nonzero pairing as the pivot. Add it to every other column with nonzero
pairing and delete it. Zero check restrictions leave the columns alone.
The tables are materialized vectors, and their order is carried through each
pivot. The coefficient map of the final table gives the common kernel of the
input rows, with a list of free coordinates that recover its coefficients.
-/

namespace QLDPCEncoding.BinaryKernelElimination

abbrev Word (n : ℕ) := Vector Bit n
abbrev Columns (n k : ℕ) := Vector (Word n) k

variable {n k : ℕ}

def word (v : Word n) : Bits (Fin n) := fun i => v[i.val]

def pairing (row column : Word n) : Bit :=
  ((List.finRange n).map fun i => word row i * word column i).sum

def check (row : Word n) : Bits (Fin n) →ₗ[Bit] Bit where
  toFun v := ∑ i, word row i * v i
  map_add' v w := by
    simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' c v := by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum, mul_left_comm]

theorem pairing_eq_check (row column : Word n) : pairing row column = check row (word column) :=
  (Fin.sum_univ_def _).symm

def combine (table : Columns n k) : Bits (Fin k) →ₗ[Bit] Bits (Fin n) :=
  Matrix.toLin' (fun i j => word table[j.val] i)

theorem combine_apply (table : Columns n k) (c : Bits (Fin k)) (i : Fin n) :
    combine table c i = ∑ j : Fin k, word table[j.val] i * c j := rfl

theorem combine_single (table : Columns n k) (j : Fin k) :
    combine table (Pi.single j 1) = word table[j.val] := by
  funext i
  simp [combine_apply, Pi.single_apply, mul_ite, eq_comm]

def unitColumns (n : ℕ) : Columns n n :=
  Vector.ofFn fun j => Vector.ofFn fun i => if i = j then 1 else 0

theorem combine_unitColumns (n : ℕ) : combine (unitColumns n) = LinearMap.id := by
  apply (Pi.basisFun Bit (Fin n)).ext
  intro j
  rw [Pi.basisFun_apply, LinearMap.id_apply, combine_single]
  funext i
  simp [unitColumns, word, Pi.single_apply, eq_comm]

/-- The updated survivors in their original order. Scalars are bits. -/
def erasePivot (table : Columns n (k + 1)) (values : Vector Bit (k + 1))
    (p : Fin (k + 1)) : Columns n k :=
  Vector.ofFn fun i =>
    let j := p.succAbove i
    Vector.ofFn fun x => table[j.val][x.val] - values[j.val] * table[p.val][x.val]

structure RowReduction (n k : ℕ) where
  size : ℕ
  columns : Columns n size
  retained : Fin size ↪ Fin k

/-- Elimination evaluates the row on each column once and uses the first pivot. -/
def eliminate (row : Word n) : {k : ℕ} → Columns n k → RowReduction n k
  | 0, table => ⟨0, table, Function.Embedding.refl _⟩
  | k + 1, table =>
    let values := table.map (pairing row)
    match Fin.find? (fun p : Fin (k + 1) => decide (values[p.val] ≠ 0)) with
    | none => ⟨k + 1, table, Function.Embedding.refl _⟩
    | some p => ⟨k, erasePivot table values p, ⟨p.succAbove, p.succAbove_right_injective⟩⟩

private def insertZero (p : Fin (k + 1)) : Bits (Fin k) →ₗ[Bit] Bits (Fin (k + 1)) where
  toFun v := Fin.insertNth (α := fun _ => Bit) p 0 v
  map_add' v w := by
    funext j
    let f := Fin.insertNth (α := fun _ => Bit) p 0
    change f (v + w) j = f v j + f w j
    revert j
    rw [Fin.forall_iff_succAbove p]
    exact ⟨by simp [f], fun i => by simp [f, Pi.add_apply]⟩
  map_smul' c v := by
    funext j
    let f := Fin.insertNth (α := fun _ => Bit) p 0
    change f (c • v) j = c * f v j
    revert j
    rw [Fin.forall_iff_succAbove p]
    exact ⟨by simp [f], fun i => by simp [f, Pi.smul_apply, smul_eq_mul]⟩

private theorem insertZero_same (p : Fin (k + 1)) (v : Bits (Fin k)) :
    insertZero p v p = 0 := Fin.insertNth_apply_same (α := fun _ => Bit) p 0 v

private theorem insertZero_succAbove (p : Fin (k + 1)) (v : Bits (Fin k)) (i : Fin k) :
    insertZero p v (p.succAbove i) = v i :=
  Fin.insertNth_apply_succAbove (α := fun _ => Bit) p 0 v i

private theorem insertZero_single (p : Fin (k + 1)) (i : Fin k) :
    insertZero p (Pi.single i 1) = Pi.single (p.succAbove i) 1 := by
  funext j
  revert j
  rw [Fin.forall_iff_succAbove p]
  constructor
  · simp [insertZero_same, Ne.symm (Fin.succAbove_ne p i)]
  · intro s
    simp [insertZero_succAbove, Pi.single_apply]

private def liftCoefficients (p : Fin (k + 1)) (r : Bits (Fin (k + 1)) →ₗ[Bit] Bit) :
    Bits (Fin k) →ₗ[Bit] Bits (Fin (k + 1)) :=
  (LinearMap.id - r.smulRight (Pi.single p 1)).comp (insertZero p)

private theorem liftCoefficients_apply (p : Fin (k + 1))
    (r : Bits (Fin (k + 1)) →ₗ[Bit] Bit) (v : Bits (Fin k)) :
    liftCoefficients p r v = insertZero p v - r (insertZero p v) • Pi.single p 1 := rfl

private theorem liftCoefficients_injective (p : Fin (k + 1))
    (r : Bits (Fin (k + 1)) →ₗ[Bit] Bit) :
    Function.Injective (liftCoefficients p r) := by
  intro x y h
  funext i
  have hi := congrFun h (p.succAbove i)
  simpa [liftCoefficients_apply, insertZero_succAbove, Pi.single_apply, Fin.succAbove_ne] using hi

private theorem liftCoefficients_range (p : Fin (k + 1))
    (r : Bits (Fin (k + 1)) →ₗ[Bit] Bit) (hp : r (Pi.single p 1) = 1) :
    LinearMap.range (liftCoefficients p r) = LinearMap.ker r := by
  ext v
  rw [LinearMap.mem_range, LinearMap.mem_ker]
  constructor
  · rintro ⟨z, rfl⟩
    simp [liftCoefficients_apply, hp]
  · intro hv
    let z : Bits (Fin k) := fun i => v (p.succAbove i)
    refine ⟨z, ?_⟩
    have hz : insertZero p z = v - v p • Pi.single p 1 := by
      funext j
      revert j
      rw [Fin.forall_iff_succAbove p]
      constructor
      · simp [insertZero_same]
      · intro i
        simp [z, insertZero_succAbove, Fin.succAbove_ne]
    rw [liftCoefficients_apply, hz]
    simp [hv, hp, sub_eq_add_neg, add_assoc]
    exact binary_add_self _

set_option maxHeartbeats 800000 in
private theorem combine_erasePivot (row : Word n) (table : Columns n (k + 1))
    (p : Fin (k + 1)) :
    combine (erasePivot table (table.map (pairing row)) p) =
      (combine table).comp (liftCoefficients p ((check row).comp (combine table))) := by
  apply (Pi.basisFun Bit (Fin k)).ext
  intro i
  rw [Pi.basisFun_apply, LinearMap.comp_apply, combine_single, liftCoefficients_apply,
    insertZero_single, map_sub, map_smul, combine_single, combine_single,
    LinearMap.comp_apply, combine_single]
  funext x
  simp [erasePivot, word, pairing_eq_check]

private theorem checkOnColumns_zero (row : Word n) (table : Columns n k)
    (h : ∀ i : Fin k, pairing row table[i.val] = 0) :
    (check row).comp (combine table) = 0 := by
  apply (Pi.basisFun Bit (Fin k)).ext
  intro i
  rw [Pi.basisFun_apply, LinearMap.comp_apply, LinearMap.zero_apply,
    combine_single, ← pairing_eq_check, h]

private theorem unchanged_range (row : Word n) (table : Columns n k)
    (h : ∀ i : Fin k, pairing row table[i.val] = 0) :
    LinearMap.range (combine table) =
      LinearMap.range (combine table) ⊓ LinearMap.ker (check row) := by
  apply (inf_eq_left.mpr ?_).symm
  rintro _ ⟨v, rfl⟩
  rw [LinearMap.mem_ker, ← LinearMap.comp_apply, checkOnColumns_zero row table h]
  rfl

private theorem erased_range (row : Word n) (table : Columns n (k + 1))
    (p : Fin (k + 1)) (hp : pairing row table[p.val] = 1) :
    LinearMap.range (combine (erasePivot table (table.map (pairing row)) p)) =
      LinearMap.range (combine table) ⊓ LinearMap.ker (check row) := by
  let r := (check row).comp (combine table)
  have hunit : r (Pi.single p 1) = 1 := by
    rw [LinearMap.comp_apply, combine_single, ← pairing_eq_check]
    exact hp
  rw [combine_erasePivot, LinearMap.range_comp, liftCoefficients_range p r hunit]
  ext v
  constructor
  · rintro ⟨z, hz, rfl⟩
    exact ⟨LinearMap.mem_range_self _ _, hz⟩
  · rintro ⟨⟨z, rfl⟩, hz⟩
    exact ⟨z, hz, rfl⟩

set_option maxHeartbeats 800000 in
theorem eliminate_spec (row : Word n) (table : Columns n k)
    (hinj : Function.Injective (combine table)) :
    Function.Injective (combine (eliminate row table).columns) ∧
      LinearMap.range (combine (eliminate row table).columns) =
        LinearMap.range (combine table) ⊓ LinearMap.ker (check row) := by
  cases k with
  | zero =>
    exact ⟨hinj, unchanged_range row table (fun i => Fin.elim0 i)⟩
  | succ k =>
    let values := table.map (pairing row)
    let nonzero := fun p : Fin (k + 1) => decide (values[p.val] ≠ 0)
    change let result : RowReduction n (k + 1) := match Fin.find? nonzero with
      | none => ⟨k + 1, table, Function.Embedding.refl _⟩
      | some p => ⟨k, erasePivot table values p, ⟨p.succAbove, p.succAbove_right_injective⟩⟩
    Function.Injective (combine result.columns) ∧
      LinearMap.range (combine result.columns) =
        LinearMap.range (combine table) ⊓ LinearMap.ker (check row)
    cases hp : Fin.find? nonzero with
    | none =>
      refine ⟨hinj, unchanged_range row table ?_⟩
      intro i
      by_contra hi
      have he : ∃ p, nonzero p := ⟨i, by simpa [nonzero, values] using hi⟩
      rw [Fin.find?_eq_some_find_of_exists he] at hp
      contradiction
    | some p =>
      have hm : p ∈ Fin.find? nonzero := by simp [hp]
      have hn : pairing row table[p.val] ≠ 0 := by
        simpa [nonzero, values] using (Fin.mem_find?_iff.mp hm).1
      have hbit : ∀ c : Bit, c ≠ 0 → c = 1 := by decide
      have hone := hbit _ hn
      refine ⟨?_, erased_range row table p hone⟩
      rw [combine_erasePivot]
      exact hinj.comp (liftCoefficients_injective _ _)

theorem eliminate_read (row : Word n) (table : Columns n k) (read : Fin k → Fin n)
    (h : ∀ c i, combine table c (read i) = c i) :
    ∀ c i, combine (eliminate row table).columns c
      (read ((eliminate row table).retained i)) = c i := by
  cases k with
  | zero => exact h
  | succ k =>
    let values := table.map (pairing row)
    let nonzero := fun p : Fin (k + 1) => decide (values[p.val] ≠ 0)
    change let result : RowReduction n (k + 1) := match Fin.find? nonzero with
      | none => ⟨k + 1, table, Function.Embedding.refl _⟩
      | some p => ⟨k, erasePivot table values p, ⟨p.succAbove, p.succAbove_right_injective⟩⟩
    ∀ c i, combine result.columns c (read (result.retained i)) = c i
    cases Fin.find? nonzero with
    | none => exact h
    | some p =>
      dsimp only
      intro c i
      change combine (erasePivot table (table.map (pairing row)) p) c
        (read (p.succAbove i)) = c i
      rw [combine_erasePivot, LinearMap.comp_apply, h, liftCoefficients_apply]
      simp [insertZero_succAbove, Fin.succAbove_ne]

structure State (n : ℕ) where
  size : ℕ
  columns : Columns n size
  free : Vector (Fin n) size

def initial (n : ℕ) : State n :=
  ⟨n, unitColumns n, Vector.ofFn id⟩

def step (state : State n) (row : Word n) : State n :=
  let out := eliminate row state.columns
  ⟨out.size, out.columns, Vector.ofFn fun i => state.free[(out.retained i).val]⟩

def reduce (rows : List (Word n)) (start : State n) : State n :=
  rows.foldl step start

theorem step_size_le (state : State n) (row : Word n) : (step state row).size ≤ state.size := by
  let out := eliminate row state.columns
  change out.size ≤ state.size
  simpa only [Fintype.card_fin] using Fintype.card_le_of_injective out.retained out.retained.injective

theorem reduce_size_le (rows : List (Word n)) (start : State n) :
    (reduce rows start).size ≤ start.size := by
  induction rows generalizing start with
  | nil => exact le_rfl
  | cons row rows ih =>
    exact (ih (step start row)).trans (step_size_le start row)

theorem reduce_spec (rows : List (Word n)) (start : State n)
    (hinj : Function.Injective (combine start.columns)) :
    Function.Injective (combine (reduce rows start).columns) ∧
      ∀ v, v ∈ LinearMap.range (combine (reduce rows start).columns) ↔
        v ∈ LinearMap.range (combine start.columns) ∧ ∀ row ∈ rows, check row v = 0 := by
  induction rows generalizing start with
  | nil => exact ⟨hinj, by simp [reduce]⟩
  | cons row rows ih =>
    have ⟨hinj', hrange⟩ := eliminate_spec row start.columns hinj
    obtain ⟨h, hr⟩ := ih (step start row) hinj'
    refine ⟨h, fun v => ?_⟩
    change v ∈ LinearMap.range (combine (reduce rows (step start row)).columns) ↔ _
    change LinearMap.range (combine (step start row).columns) = _ at hrange
    rw [hr, hrange, Submodule.mem_inf, LinearMap.mem_ker]
    simp only [List.forall_mem_cons, and_assoc]

theorem reduce_read (rows : List (Word n)) (start : State n)
    (h : ∀ c (i : Fin start.size), combine start.columns c start.free[i.val] = c i) :
    ∀ c (i : Fin (reduce rows start).size),
      combine (reduce rows start).columns c (reduce rows start).free[i.val] = c i := by
  induction rows generalizing start with
  | nil => exact h
  | cons row rows ih =>
    refine ih (step start row) fun c i => ?_
    let out := eliminate row start.columns
    change combine out.columns c
      (Vector.ofFn fun j => start.free[(out.retained j).val])[i.val] = c i
    rw [Vector.getElem_ofFn]
    exact eliminate_read row start.columns (fun j => start.free[j.val]) h c i

def kernelColumns (rows : List (Word n)) : State n :=
  reduce rows (initial n)

theorem kernelColumns_size_le (rows : List (Word n)) : (kernelColumns rows).size ≤ n :=
  reduce_size_le rows (initial n)

theorem kernelColumns_spec (rows : List (Word n)) :
    Function.Injective (combine (kernelColumns rows).columns) ∧
      ∀ v, v ∈ LinearMap.range (combine (kernelColumns rows).columns) ↔
        ∀ row ∈ rows, check row v = 0 := by
  have hinj : Function.Injective (combine (unitColumns n)) := by
    rw [combine_unitColumns]
    exact fun _ _ h => h
  obtain ⟨hi, hv⟩ := reduce_spec rows (initial n) hinj
  refine ⟨hi, fun v => (hv v).trans ?_⟩
  change (v ∈ LinearMap.range (combine (unitColumns n)) ∧ _) ↔ _
  simp [combine_unitColumns]

theorem kernelColumns_read (rows : List (Word n)) (c : Bits (Fin (kernelColumns rows).size))
    (i : Fin (kernelColumns rows).size) :
    combine (kernelColumns rows).columns c (kernelColumns rows).free[i.val] = c i := by
  refine reduce_read rows (initial n) (fun v j => ?_) c i
  change combine (unitColumns n) v (Vector.ofFn (id : Fin n → Fin n))[j.val] = v j
  rw [combine_unitColumns, Vector.getElem_ofFn]
  rfl

end QLDPCEncoding.BinaryKernelElimination
