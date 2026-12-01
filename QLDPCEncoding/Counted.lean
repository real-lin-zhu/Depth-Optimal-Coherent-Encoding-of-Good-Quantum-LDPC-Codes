import Init.Data.List.Lemmas
import Init.Data.List.Nat.Sum
import Init.Data.Vector.Lemmas

/-!
# Work annotations for finite scans

The value follows the underlying computation. The work records only the
operations for which the caller supplies a charge.
-/

namespace QLDPCEncoding

universe u v

structure Counted (α : Type u) where
  value : α
  work : Nat

namespace Counted

variable {α β : Type u}

instance : Monad Counted where
  pure x := ⟨x, 0⟩
  bind x f :=
    let y := f x.value
    ⟨y.value, x.work + y.work⟩
  map f x := ⟨f x.value, x.work⟩

@[simp] theorem pure_value (x : α) : (pure x : Counted α).value = x := rfl
@[simp] theorem pure_work (x : α) : (pure x : Counted α).work = 0 := rfl
@[simp] theorem bind_value (x : Counted α) (f : α → Counted β) :
    (x >>= f).value = (f x.value).value := rfl
@[simp] theorem bind_work (x : Counted α) (f : α → Counted β) :
    (x >>= f).work = x.work + (f x.value).work := rfl
@[simp] theorem map_value (f : α → β) (x : Counted α) :
    (f <$> x).value = f x.value := rfl
@[simp] theorem map_work (f : α → β) (x : Counted α) :
    (f <$> x).work = x.work := rfl

variable {γ : Type v}

private def push (f : γ → Counted β) (acc : Counted (List β)) (x : γ) : Counted (List β) :=
  let y := f x
  ⟨y.value :: acc.value, acc.work + y.work⟩

/-- Accumulate the outputs and work in one pass, then restore list order. -/
def scan (xs : List γ) (f : γ → Counted β) : Counted (List β) :=
  List.reverse <$> xs.foldl (push f) (pure [])

private theorem foldl_value (xs : List γ) (f : γ → Counted β) (acc : Counted (List β)) :
    (xs.foldl (push f) acc).value = (xs.map fun x => (f x).value).reverse ++ acc.value := by
  induction xs generalizing acc with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.foldl_cons, ih, push, List.map_cons, List.reverse_cons, List.append_assoc]
    rfl

@[simp] theorem scan_value (xs : List γ) (f : γ → Counted β) :
    (scan xs f).value = xs.map (fun x => (f x).value) := by
  simp only [scan, map_value, foldl_value, pure_value, List.append_nil, List.reverse_reverse]

private theorem foldl_work (xs : List γ) (f : γ → Counted β) (acc : Counted (List β)) :
    (xs.foldl (push f) acc).work = acc.work + (xs.map fun x => (f x).work).sum := by
  induction xs generalizing acc with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.foldl_cons, ih, push, List.map_cons, List.sum_cons, Nat.add_assoc]

theorem scan_work (xs : List γ) (f : γ → Counted β) :
    (scan xs f).work = (xs.map fun x => (f x).work).sum := by
  simp only [scan, map_work, foldl_work, pure_work, Nat.zero_add]

theorem scan_work_le_sum (xs : List γ) (f : γ → Counted β) (bound : γ → Nat)
    (h : ∀ x ∈ xs, (f x).work ≤ bound x) :
    (scan xs f).work ≤ (xs.map bound).sum := by
  rw [scan_work]
  induction xs with
  | nil => exact Nat.le_refl _
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons]
    exact Nat.add_le_add (h x (List.mem_cons_self ..))
      (ih (fun y hy => h y (List.mem_cons_of_mem x hy)))

theorem scan_work_le (xs : List γ) (f : γ → Counted β) (bound : Nat)
    (h : ∀ x ∈ xs, (f x).work ≤ bound) :
    (scan xs f).work ≤ xs.length * bound := by
  have hs := scan_work_le_sum xs f (fun _ => bound) h
  simpa only [List.map_const', List.sum_replicate_nat] using hs

/-- Materialize a fixed-size array and add the charges of its entries. -/
def vector {n : Nat} (f : Fin n → Counted α) : Counted (Vector α n) :=
  let entries := Vector.ofFn f
  ⟨entries.map Counted.value, ((List.finRange n).map fun i => (entries[i.val]).work).sum⟩

@[simp] theorem vector_get {n : Nat} (f : Fin n → Counted α) (i : Fin n) :
    (vector f).value[i.val] = (f i).value := by
  simp [vector]

theorem vector_work {n : Nat} (f : Fin n → Counted α) :
    (vector f).work = ((List.finRange n).map fun i => (f i).work).sum := by
  simp only [vector, Vector.getElem_ofFn]

theorem vector_work_le {n : Nat} (f : Fin n → Counted α) (bound : Nat) (h : ∀ i, (f i).work ≤ bound) :
    (vector f).work ≤ n * bound := by
  have hs := scan_work_le (List.finRange n) f bound (fun i _ => h i)
  simpa only [vector_work, scan_work, List.length_finRange] using hs

end Counted

end QLDPCEncoding
