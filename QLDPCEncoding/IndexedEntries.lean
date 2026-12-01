import QLDPCEncoding.BinaryIndexWork
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.List.OfFn

/-!
# Computing one entry of an ordered output

An indexed output stores its size and a function computing one entry.
Products split an index into its two coordinates. Constructing,
reversing, or relabelling such an output retains the entry function.
-/

namespace QLDPCEncoding

universe u

/-- A counted reader with an exact finite ordering. -/
structure CountedIndexOrder (size : ℕ) (A : Type u) where
  order : Fin size ≃ A
  entry : Fin size → Counted A
  entry_value : ∀ i, (entry i).value = order i

namespace CountedIndexOrder

open BinaryWordWork

variable {A B : Type u} {m n : ℕ}

def ofEquiv (order : Fin n ≃ A) : CountedIndexOrder n A :=
  ⟨order, fun i => pure (order i), fun _ => rfl⟩

instance : Coe (Fin n ≃ A) (CountedIndexOrder n A) := ⟨ofEquiv⟩

def product (left : CountedIndexOrder m A) (right : CountedIndexOrder n B) :
    CountedIndexOrder (m * n) (A × B) where
  order := finProdFinEquiv.symm.trans (left.order.prodCongr right.order)
  entry i :=
    let split := splitProductOrdinalWithWork i
    let a := left.entry split.value.1
    let b := right.entry split.value.2
    ⟨(a.value, b.value), split.work + (a.work + b.work)⟩
  entry_value i := by
    simp only [splitProductOrdinalWithWork_value, left.entry_value, right.entry_value, Equiv.trans_apply]
    rfl

theorem product_entry_work_le (left : CountedIndexOrder m A) (right : CountedIndexOrder n B)
    (U V : ℕ) (hLeft : ∀ i, (left.entry i).work ≤ U) (hRight : ∀ i, (right.entry i).work ≤ V)
    (i : Fin (m * n)) :
    ((left.product right).entry i).work ≤ indexWorkBound (m * n) + (U + V) :=
  Nat.add_le_add (splitProductOrdinalWithWork_index_bound i) (Nat.add_le_add (hLeft _) (hRight _))

end CountedIndexOrder

structure IndexedEntries (A : Type u) where
  size : ℕ
  entry : Fin size → Counted A

namespace IndexedEntries

open BinaryWordWork

variable {A B : Type u}

def values (out : IndexedEntries A) : List A := List.ofFn fun i => (out.entry i).value

@[simp] theorem values_length (out : IndexedEntries A) : out.values.length = out.size :=
  List.length_ofFn

def map (f : A → B) (out : IndexedEntries A) : IndexedEntries B :=
  ⟨out.size, fun i => f <$> out.entry i⟩

@[simp] theorem values_map (f : A → B) (out : IndexedEntries A) :
    (out.map f).values = out.values.map f := by
  simp only [map, values, Counted.map_value, List.ofFn_comp']

def reverse (out : IndexedEntries A) : IndexedEntries A :=
  ⟨out.size, fun i =>
    let index := reverseOrdinalWithWork i
    let result := out.entry index.value
    ⟨result.value, index.work + result.work⟩⟩

theorem values_reverse (out : IndexedEntries A) : out.reverse.values = out.values.reverse := by
  apply List.ext_getElem
  · simp [reverse]
  intro i hi hj
  rw [List.getElem_reverse]
  simp only [reverse, values, List.getElem_ofFn, List.length_ofFn, reverseOrdinalWithWork_value]
  congr
  apply Fin.ext
  change out.size - (i + 1) = out.size - 1 - i
  rw [Nat.sub_sub, Nat.add_comm 1 i]

theorem reverse_entry_work_le (out : IndexedEntries A) (K : ℕ)
    (h : ∀ i, (out.entry i).work ≤ K) (j : Fin out.size) :
    (out.reverse.entry j).work ≤ indexWorkBound out.size + K :=
  Nat.add_le_add (reverseOrdinalWithWork_work_le j) (h _)

/-- Store a computed size and use its specification to type the reader. -/
def ofSize {n : ℕ} (size : ℕ) (spec : size = n) (f : Fin n → Counted A) : IndexedEntries A :=
  ⟨size, fun i => f (i.cast spec)⟩

theorem ofSize_eq {n : ℕ} (size : ℕ) (spec : size = n) (f : Fin n → Counted A) :
    ofSize size spec f = ⟨n, f⟩ := by
  subst size
  rfl

private def productEntry {m n : ℕ} (f : Fin m → Fin n → Counted A) (i : Fin (m * n)) : Counted A :=
  let split := splitProductOrdinalWithWork i
  let result := f split.value.1 split.value.2
  ⟨result.value, split.work + result.work⟩

def product {m n : ℕ} (f : Fin m → Fin n → Counted A) : IndexedEntries A :=
  ⟨m * n, productEntry f⟩

def productOfSize {m n : ℕ} (size : ℕ) (spec : size = m * n) (f : Fin m → Fin n → Counted A) :
    IndexedEntries A :=
  ofSize size spec (productEntry f)

theorem productOfSize_eq {m n : ℕ} (size : ℕ) (spec : size = m * n) (f : Fin m → Fin n → Counted A) :
    productOfSize size spec f = product f :=
  ofSize_eq _ _ _

/-- Prepare the product size once, keeping the same row-major reader. -/
def productWithWork {m n : ℕ} (f : Fin m → Fin n → Counted A) : Counted (IndexedEntries A) :=
  let size := multiplyNatWithWork m n
  ⟨productOfSize size.value (multiplyNatWithWork_value m n) f, size.work + 4⟩

theorem productWithWork_value {m n : ℕ} (f : Fin m → Fin n → Counted A) :
    (productWithWork f).value = product f := by
  simp only [productWithWork, productOfSize_eq]

theorem productWithWork_work {m n : ℕ} (f : Fin m → Fin n → Counted A) :
    (productWithWork f).work = (multiplyNatWithWork m n).work + 4 := rfl

theorem values_product {m n : ℕ} (f : Fin m → Fin n → Counted A) :
    (product f).values = (List.ofFn fun i : Fin m => List.ofFn fun j : Fin n => (f i j).value).flatten := by
  unfold product values productEntry
  simp only [splitProductOrdinalWithWork_value]
  rw [List.ofFn_mul]
  congr 1
  apply congrArg List.ofFn
  funext i
  apply congrArg List.ofFn
  funext j
  have h : (⟨i.val * n + j.val, by
      calc
        i.val * n + j.val < (i.val + 1) * n :=
          (Nat.add_lt_add_left j.isLt _).trans_eq (by rw [Nat.add_mul, one_mul])
        _ ≤ m * n := Nat.mul_le_mul_right _ i.isLt⟩ : Fin (m * n)) = finProdFinEquiv (i, j) :=
    Fin.ext (by change i.val * n + j.val = j.val + n * i.val; ac_rfl)
  simp only [h, Equiv.symm_apply_apply]

theorem product_entry_work_le {m n : ℕ} (f : Fin m → Fin n → Counted A) (K : ℕ)
    (h : ∀ i j, (f i j).work ≤ K) (p : Fin (m * n)) :
    ((product f).entry p).work ≤ indexWorkBound (m * n) + K :=
  Nat.add_le_add (splitProductOrdinalWithWork_index_bound p) (h _ _)

/-- An out-of-range query returns no entry. -/
def read (out : IndexedEntries A) (i : ℕ) : Counted (Option A) :=
  if h : i < out.size then some <$> out.entry ⟨i, h⟩ else pure none

theorem read_value (out : IndexedEntries A) (i : ℕ) : (out.read i).value = out.values[i]? := by
  by_cases h : i < out.size
  · have h' : i < out.values.length := by simpa only [values_length] using h
    rw [List.getElem?_eq_getElem h']
    simp only [read, dif_pos h, Counted.map_value, values, List.getElem_ofFn]
  · have h' : out.values.length ≤ i := by simpa only [values_length] using Nat.le_of_not_gt h
    simp only [read, dif_neg h, Counted.pure_value, List.getElem?_eq_none_iff.mpr h']

theorem read_work_le (out : IndexedEntries A) (K : ℕ) (h : ∀ i, (out.entry i).work ≤ K) (i : ℕ) :
    (out.read i).work ≤ K := by
  unfold read
  split
  · exact h _
  · exact Nat.zero_le _

def readList : List A → ℕ → Counted (Option A)
  | [], _ => ⟨none, 1⟩
  | item :: _, 0 => ⟨some item, 2⟩
  | _ :: rest, j + 1 =>
    let item := readList rest j
    ⟨item.value, 2 + item.work⟩

theorem readList_value (xs : List A) (j : ℕ) : (readList xs j).value = xs[j]? := by
  induction xs generalizing j with
  | nil => cases j <;> rfl
  | cons x rest ih => cases j with
    | zero => rfl
    | succ j => exact ih j

theorem readList_work_le (xs : List A) (j : ℕ) : (readList xs j).work ≤ 2 * (xs.length + 1) := by
  induction xs generalizing j with
  | nil => simp [readList]
  | cons x rest ih =>
    cases j with
    | zero => simp [readList]; omega
    | succ j =>
      have ht := ih j
      simp only [readList, List.length_cons]
      omega

private theorem readList_some (xs : List A) (i : Fin xs.length) :
    (readList xs i.val).value = some xs[i.val] :=
  (readList_value xs i.val).trans (List.getElem?_eq_getElem i.isLt)

def ofList (xs : List A) : IndexedEntries A :=
  ⟨xs.length, fun i =>
    let out := readList xs i.val
    ⟨out.value.get (by rw [readList_some xs i]; rfl), out.work⟩⟩

theorem ofList_entry_value (xs : List A) (i : Fin xs.length) :
    ((ofList xs).entry i).value = xs[i.val] := by
  apply Option.some.inj
  exact (Option.some_get _).trans (readList_some xs i)

@[simp] theorem values_ofList (xs : List A) : (ofList xs).values = xs := by
  change (List.ofFn fun i : Fin xs.length => ((ofList xs).entry i).value) = xs
  exact (congrArg List.ofFn (funext (ofList_entry_value xs))).trans (List.ofFn_getElem (xs := xs))

theorem ofList_entry_work_le (xs : List A) (i : Fin xs.length) :
    ((ofList xs).entry i).work ≤ 2 * (xs.length + 1) :=
  readList_work_le xs i.val

/-- Locate a layer by scanning the descriptor list, then read one entry of that layer. -/
def readLayer (layers : List (IndexedEntries A)) (j i : ℕ) : Counted (Option A) := do
  let row ← readList layers j
  match row with
  | none => pure none
  | some l => l.read i

theorem readLayer_value (layers : List (IndexedEntries A)) (j i : ℕ) :
    (readLayer layers j i).value = ((layers.map values)[j]?).bind (fun xs => xs[i]?) := by
  simp only [readLayer, Counted.bind_value, readList_value, List.getElem?_map]
  cases layers[j]? <;> simp [read_value]

theorem readLayer_work_le (layers : List (IndexedEntries A)) (K : ℕ)
    (h : ∀ row ∈ layers, ∀ i, (row.entry i).work ≤ K) (j i : ℕ) :
    (readLayer layers j i).work ≤ 2 * (layers.length + 1) + K := by
  simp only [readLayer, Counted.bind_work, readList_value]
  apply Nat.add_le_add (readList_work_le layers j)
  split
  · exact Nat.zero_le _
  · rename_i layer he
    exact read_work_le layer K (h layer (List.mem_of_getElem? he)) i

end IndexedEntries

end QLDPCEncoding
