import QLDPCEncoding.BitListing
import QLDPCEncoding.Counted

/-!
# Counted binary framing

Each record is copied into a reverse accumulator with its opening marker.
One final pass writes the accumulator in order and appends the end marker.
-/

namespace QLDPCEncoding.BitListing

universe u

private def pushBit (acc : Counted (List Bool)) (bit : Bool) : Counted (List Bool) :=
  ⟨bit :: acc.value, acc.work + 3⟩

private def reverseInto (bits suffix : List Bool) : Counted (List Bool) :=
  bits.foldl pushBit ⟨suffix, 1⟩

private theorem reverseInto_spec (bits suffix : List Bool) :
    reverseInto bits suffix = ⟨bits.reverse ++ suffix, 3 * bits.length + 1⟩ := by
  have h (xs : List Bool) (acc : Counted (List Bool)) :
      xs.foldl pushBit acc = ⟨xs.reverse ++ acc.value, acc.work + 3 * xs.length⟩ := by
    induction xs generalizing acc with
    | nil => cases acc <;> rfl
    | cons b xs ih =>
      rw [List.foldl_cons, ih]
      simp only [pushBit, List.reverse_cons, List.append_assoc, List.singleton_append, List.length_cons]
      congr 1
      omega
  simpa [reverseInto, Nat.add_comm] using h bits ⟨suffix, 1⟩

/-- Copy the left stream into place with two linear passes. -/
def appendWithWork (before after : List Bool) : Counted (List Bool) :=
  let reversed := reverseInto before []
  let joined := reverseInto reversed.value after
  ⟨joined.value, reversed.work + joined.work⟩

@[simp] theorem appendWithWork_value (before after : List Bool) :
    (appendWithWork before after).value = before ++ after := by
  simp only [appendWithWork, reverseInto_spec, List.append_nil, List.reverse_reverse]

theorem appendWithWork_work (before after : List Bool) :
    (appendWithWork before after).work = 6 * before.length + 2 := by
  simp only [appendWithWork, reverseInto_spec, List.append_nil, List.length_reverse]
  omega

/-- Join two produced streams and include both writers' work. -/
def concatWithWork (left right : Counted (List Bool)) : Counted (List Bool) :=
  let joined := appendWithWork left.value right.value
  ⟨joined.value, left.work + right.work + joined.work⟩

@[simp] theorem concatWithWork_value (left right : Counted (List Bool)) :
    (concatWithWork left right).value = left.value ++ right.value :=
  appendWithWork_value _ _

theorem concatWithWork_work_le (left right : Counted (List Bool)) (C : Nat)
    (hl : left.work ≤ C * (left.value.length + 1)) (hr : right.work ≤ C * (right.value.length + 1)) :
    (concatWithWork left right).work ≤ (2 * C + 8) * ((concatWithWork left right).value.length + 1) := by
  have hLen : (left.value.length + 1) + (right.value.length + 1) ≤
      2 * (left.value.length + right.value.length + 1) := by omega
  have hBoth : left.work + right.work ≤ C * ((left.value.length + 1) + (right.value.length + 1)) := by
    rw [Nat.mul_add]
    exact Nat.add_le_add hl hr
  have hCopy : 6 * left.value.length + 2 ≤ 8 * (left.value.length + right.value.length + 1) := by omega
  simp only [concatWithWork, appendWithWork_value, appendWithWork_work, List.length_append]
  rw [Nat.add_mul]
  apply Nat.add_le_add _ hCopy
  calc
    _ ≤ C * ((left.value.length + 1) + (right.value.length + 1)) := hBoth
    _ ≤ C * (2 * (left.value.length + right.value.length + 1)) := Nat.mul_le_mul_left _ hLen
    _ = _ := by rw [← Nat.mul_assoc, Nat.mul_comm C 2]

variable {A : Type u}

private def pushRecord (write : A → Counted (List Bool)) (acc : Counted (List Bool)) (x : A) :
    Counted (List Bool) :=
  let bits := write x
  let next := reverseInto bits.value (true :: acc.value)
  ⟨next.value, acc.work + bits.work + next.work + 4⟩

private theorem foldRecords_value (write : A → Counted (List Bool)) (xs : List A) (acc : Counted (List Bool)) :
    (xs.foldl (pushRecord write) acc).value =
      (xs.flatMap (fun x => true :: (write x).value)).reverse ++ acc.value := by
  induction xs generalizing acc with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.foldl_cons, ih, pushRecord, reverseInto_spec, List.flatMap_cons, List.reverse_append,
      List.reverse_cons, List.append_assoc, List.singleton_append]

private theorem foldRecords_work_le (write : A → Counted (List Bool)) (xs : List A) (acc : Counted (List Bool))
    (C : Nat) (h : ∀ x ∈ xs, (write x).work ≤ C * ((write x).value.length + 1)) :
    (xs.foldl (pushRecord write) acc).work ≤
      acc.work + (C + 5) * (xs.flatMap (fun x => true :: (write x).value)).length := by
  induction xs generalizing acc with
  | nil => simp
  | cons x xs ih =>
    rw [List.foldl_cons]
    apply Nat.le_trans (ih (pushRecord write acc x) (fun y hy => h y (List.mem_cons_of_mem x hy)))
    have hx := h x (List.mem_cons_self ..)
    have hMark : 3 * (write x).value.length + 1 + 4 ≤ 5 * ((write x).value.length + 1) := by omega
    have hRecord := Nat.add_le_add hx hMark
    simp only [pushRecord, reverseInto_spec, List.flatMap_cons, List.length_append, List.length_cons,
      Nat.mul_add, Nat.add_mul] at hRecord ⊢
    omega

/-- Write the same opening and end markers as `list`, in linear copying work. -/
def listWithWork (write : A → Counted (List Bool)) (xs : List A) : Counted (List Bool) :=
  let reversed := xs.foldl (pushRecord write) ⟨[], 1⟩
  let result := reverseInto reversed.value [false]
  ⟨result.value, reversed.work + result.work + 1⟩

@[simp] theorem listWithWork_value (write : A → Counted (List Bool)) (xs : List A) :
    (listWithWork write xs).value = list (fun x => (write x).value) xs := by
  simp only [listWithWork, reverseInto_spec, foldRecords_value, List.append_nil, List.reverse_reverse, list]

theorem listWithWork_work_le (write : A → Counted (List Bool)) (xs : List A) (C : Nat)
    (h : ∀ x ∈ xs, (write x).work ≤ C * ((write x).value.length + 1)) :
    (listWithWork write xs).work ≤ (C + 8) * (listWithWork write xs).value.length := by
  have hLoop := foldRecords_work_le write xs ⟨[], 1⟩ C h
  simp only [listWithWork, reverseInto_spec, foldRecords_value, List.append_nil, List.length_reverse,
    List.length_append, List.length_singleton, Nat.mul_add, Nat.add_mul, Nat.mul_one] at hLoop ⊢
  omega

end QLDPCEncoding.BitListing
