import QLDPCEncoding.Counted
import Mathlib.Data.List.ProdSigma
import Mathlib.Tactic.Ring

/-!
# Work of traversing lists

The forward passes charge for visiting each element. A separate pass
charges for restoring the order of the accumulated results.
-/

namespace QLDPCEncoding.Counted

variable {A B C : Type*}

private def reverseStep (acc : Counted (List A)) (x : A) : Counted (List A) :=
  ⟨x :: acc.value, acc.work + 3⟩

/-- Reverse a list, charging for each copied node and the final stop. -/
def reverseWithWork (xs : List A) : Counted (List A) :=
  xs.foldl reverseStep ⟨[], 1⟩

private theorem reverseFold_spec (xs : List A) (acc : Counted (List A)) :
    xs.foldl reverseStep acc = ⟨xs.reverse ++ acc.value, acc.work + 3 * xs.length⟩ := by
  induction xs generalizing acc with
  | nil => cases acc; simp
  | cons x xs ih =>
    rw [List.foldl_cons, ih]
    simp only [reverseStep, List.reverse_cons, List.append_assoc, List.singleton_append, List.length_cons]
    congr 1
    omega

@[simp] theorem reverseWithWork_value (xs : List A) : (reverseWithWork xs).value = xs.reverse := by
  simp only [reverseWithWork, reverseFold_spec, List.append_nil]

theorem reverseWithWork_work (xs : List A) : (reverseWithWork xs).work = 3 * xs.length + 1 := by
  simp only [reverseWithWork, reverseFold_spec, Nat.add_comm 1]

private def restoreOrder (reversed : Counted (List B)) : Counted (List B) :=
  let result := reverseWithWork reversed.value
  ⟨result.value, reversed.work + result.work⟩

private theorem restoreOrder_value (reversed : Counted (List B)) :
    (restoreOrder reversed).value = reversed.value.reverse := by
  simp only [restoreOrder, reverseWithWork_value]

private theorem restoreOrder_work (reversed : Counted (List B)) :
    (restoreOrder reversed).work = reversed.work + (3 * reversed.value.length + 1) := by
  simp only [restoreOrder, reverseWithWork_work]

private def selectStep (visit : A → Counted (Option B)) (acc : Counted (List B)) (x : A) :
    Counted (List B) :=
  let result := visit x
  let next := result.value.elim acc.value (fun y => y :: acc.value)
  ⟨next, acc.work + result.work + 6⟩

private theorem selectFold_value (xs : List A) (visit : A → Counted (Option B)) (acc : Counted (List B)) :
    (xs.foldl (selectStep visit) acc).value = (xs.filterMap fun x => (visit x).value).reverse ++ acc.value := by
  induction xs generalizing acc with
  | nil => rfl
  | cons x xs ih =>
    rw [List.foldl_cons, ih]
    cases h : (visit x).value <;> simp [selectStep, h, List.reverse_cons, List.append_assoc]

private theorem selectFold_work (xs : List A) (visit : A → Counted (Option B)) (acc : Counted (List B)) :
    (xs.foldl (selectStep visit) acc).work = acc.work + (xs.map fun x => (visit x).work).sum + 6 * xs.length := by
  induction xs generalizing acc with
  | nil => simp
  | cons x xs ih =>
    rw [List.foldl_cons, ih]
    simp only [selectStep, List.map_cons, List.sum_cons, List.length_cons]
    omega

private theorem selectFold_work_le (xs : List A) (visit : A → Counted (Option B)) (acc : Counted (List B))
    (K : ℕ) (h : ∀ x ∈ xs, (visit x).work ≤ K) :
    (xs.foldl (selectStep visit) acc).work ≤ acc.work + xs.length * (K + 6) := by
  have hs := scan_work_le xs visit K h
  rw [scan_work] at hs
  rw [selectFold_work, Nat.mul_add]
  omega

/-- Visit each item, keeping the results supplied by the visitor. -/
def filterMapWithWork (xs : List A) (visit : A → Counted (Option B)) : Counted (List B) :=
  restoreOrder (xs.foldl (selectStep visit) ⟨[], 1⟩)

@[simp] theorem filterMapWithWork_value (xs : List A) (visit : A → Counted (Option B)) :
    (filterMapWithWork xs visit).value = xs.filterMap fun x => (visit x).value := by
  simp only [filterMapWithWork, restoreOrder_value, selectFold_value, List.append_nil, List.reverse_reverse]

theorem filterMapWithWork_work_le (xs : List A) (visit : A → Counted (Option B))
    (K : ℕ) (h : ∀ x ∈ xs, (visit x).work ≤ K) :
    (filterMapWithWork xs visit).work ≤ xs.length * (K + 9) + 2 := by
  simp only [filterMapWithWork, restoreOrder_work, selectFold_value, List.append_nil, List.length_reverse]
  calc
    _ ≤ (1 + xs.length * (K + 6)) + (3 * xs.length + 1) :=
      Nat.add_le_add (selectFold_work_le xs visit ⟨[], 1⟩ K h)
        (Nat.add_le_add_right (Nat.mul_le_mul_left _ (List.length_filterMap_le _ _)) _)
    _ = _ := by ring

/-- Map a counted operation over a list, including both traversal passes. -/
def mapListWithWork (xs : List A) (visit : A → Counted B) : Counted (List B) :=
  filterMapWithWork xs (fun x => some <$> visit x)

@[simp] theorem mapListWithWork_value (xs : List A) (visit : A → Counted B) :
    (mapListWithWork xs visit).value = xs.map fun x => (visit x).value := by
  simp only [mapListWithWork, filterMapWithWork_value, map_value, List.filterMap_eq_map']

theorem mapListWithWork_work_le_sum (xs : List A) (visit : A → Counted B)
    (budget : A → ℕ) (h : ∀ x ∈ xs, (visit x).work ≤ budget x) :
    (mapListWithWork xs visit).work ≤ (xs.map budget).sum + 9 * xs.length + 2 := by
  have hs := scan_work_le_sum xs visit budget h
  rw [scan_work] at hs
  simp only [mapListWithWork, filterMapWithWork, restoreOrder_work, selectFold_work, selectFold_value,
    map_work, map_value, List.filterMap_eq_map', List.append_nil, List.length_reverse, List.length_map]
  omega

private def productStep (right : List B) (visit : A → B → Counted C) (acc : Counted (List C)) (a : A) :
    Counted (List C) :=
  let row := right.foldl (selectStep (fun b => some <$> visit a b)) acc
  ⟨row.value, row.work + 3⟩

private theorem productFold_value (left : List A) (right : List B) (visit : A → B → Counted C)
    (acc : Counted (List C)) :
    (left.foldl (productStep right visit) acc).value =
      ((left ×ˢ right).map fun p => (visit p.1 p.2).value).reverse ++ acc.value := by
  induction left generalizing acc with
  | nil => rfl
  | cons a left ih =>
    simp only [List.foldl_cons, ih, productStep, selectFold_value, map_value, List.filterMap_eq_map',
      List.product_cons, List.map_append, List.map_map, List.reverse_append, List.append_assoc]
    rfl

private theorem productFold_work_le (left : List A) (right : List B) (visit : A → B → Counted C)
    (acc : Counted (List C)) (K : ℕ) (h : ∀ a ∈ left, ∀ b ∈ right, (visit a b).work ≤ K) :
    (left.foldl (productStep right visit) acc).work ≤ acc.work + left.length * (right.length * (K + 6) + 3) := by
  induction left generalizing acc with
  | nil => simp
  | cons a left ih =>
    rw [List.foldl_cons]
    refine (ih (productStep right visit acc a) (fun a' ha => h a' (List.mem_cons_of_mem a ha))).trans ?_
    have ha := selectFold_work_le right (fun b => some <$> visit a b) acc K
      (fun b hb => by simpa only [map_work] using h a (List.mem_cons_self ..) b hb)
    simp only [productStep, List.length_cons, Nat.succ_mul]
    omega

/-- Send the pairs in row-major order using one output accumulator. -/
def productMapWithWork (left : List A) (right : List B) (visit : A → B → Counted C) : Counted (List C) :=
  restoreOrder (left.foldl (productStep right visit) ⟨[], 1⟩)

@[simp] theorem productMapWithWork_value (left : List A) (right : List B) (visit : A → B → Counted C) :
    (productMapWithWork left right visit).value = (left ×ˢ right).map fun p => (visit p.1 p.2).value := by
  simp only [productMapWithWork, restoreOrder_value, productFold_value, List.append_nil, List.reverse_reverse]

theorem productMapWithWork_work_le (left : List A) (right : List B) (visit : A → B → Counted C)
    (K : ℕ) (h : ∀ a ∈ left, ∀ b ∈ right, (visit a b).work ≤ K) :
    (productMapWithWork left right visit).work ≤ left.length * right.length * (K + 9) + 3 * left.length + 2 := by
  simp only [productMapWithWork, restoreOrder_work, productFold_value, List.append_nil, List.length_reverse,
    List.length_map, List.length_product]
  calc
    _ ≤ (1 + left.length * (right.length * (K + 6) + 3)) + (3 * (left.length * right.length) + 1) :=
      Nat.add_le_add_right (productFold_work_le left right visit ⟨[], 1⟩ K h) _
    _ = _ := by ring

end QLDPCEncoding.Counted
