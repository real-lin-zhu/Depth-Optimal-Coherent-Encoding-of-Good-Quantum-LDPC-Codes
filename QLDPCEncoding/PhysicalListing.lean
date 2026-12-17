import QLDPCEncoding.PhysicalCNOT
import QLDPCEncoding.Counted
import Init.Data.List.Nat.Sum
import Init.Data.List.Nat.TakeDrop

/-!
# Binary output with record boundaries

A list writes a one bit before each entry and ends with a zero bit.
Fixed-width fields and lists can be concatenated without losing their
boundaries. The lengths count the bits written, including the markers.
-/

namespace QLDPCEncoding.BitListing

universe u v

variable {A : Type u} {B : Type v}

def IsPrefixCode (write : A → List Bool) : Prop :=
  ∀ {x y tailX tailY}, write x ++ tailX = write y ++ tailY → x = y ∧ tailX = tailY

theorem IsPrefixCode.injective {write : A → List Bool} (h : IsPrefixCode write) :
    Function.Injective write := by
  intro x y he
  exact (h (tailX := []) (tailY := []) (congrArg (· ++ []) he)).1

theorem IsPrefixCode.comp {write : B → List Bool} (h : IsPrefixCode write)
    {f : A → B} (hf : Function.Injective f) : IsPrefixCode (write ∘ f) := by
  intro x y tx ty he
  obtain ⟨hv, ht⟩ := h he
  exact ⟨hf hv, ht⟩

theorem prefixCode_of_fixed_width {write : A → List Bool} (width : Nat)
    (hWidth : ∀ x, (write x).length = width) (hi : Function.Injective write) :
    IsPrefixCode write := by
  intro x y tx ty he
  have hx : (write x ++ tx).take width = write x := by
    rw [← hWidth x, List.take_append_length]
  have hy : (write y ++ ty).take width = write y := by
    rw [← hWidth y, List.take_append_length]
  have hv : write x = write y := hx.symm.trans (congrArg (List.take width) he |>.trans hy)
  refine ⟨hi hv, ?_⟩
  rw [hv] at he
  simpa only [List.drop_append_length] using congrArg (List.drop (write y).length) he

def pair (left : A → List Bool) (right : B → List Bool) (p : A × B) : List Bool :=
  left p.1 ++ right p.2

theorem prefixCode_pair {left : A → List Bool} {right : B → List Bool}
    (hL : IsPrefixCode left) (hR : IsPrefixCode right) : IsPrefixCode (pair left right) := by
  intro x y tx ty he
  simp only [pair, List.append_assoc] at he
  obtain ⟨h₁, ht⟩ := hL he
  obtain ⟨h₂, hr⟩ := hR ht
  exact ⟨Prod.ext h₁ h₂, hr⟩

def list (write : A → List Bool) (xs : List A) : List Bool :=
  xs.flatMap (fun x => true :: write x) ++ [false]

@[simp] theorem list_nil (write : A → List Bool) : list write [] = [false] := rfl

@[simp] theorem list_cons (write : A → List Bool) (x : A) (xs : List A) :
    list write (x :: xs) = true :: (write x ++ list write xs) := by
  simp [list, List.append_assoc]

theorem prefixCode_list {write : A → List Bool} (h : IsPrefixCode write) :
    IsPrefixCode (list write) := by
  intro xs ys tx ty he
  induction xs generalizing ys tx ty with
  | nil =>
    cases ys with
    | nil => simpa using he
    | cons y ys => simp at he
  | cons x xs ih =>
    cases ys with
    | nil => simp at he
    | cons y ys =>
      simp only [list_cons, List.cons_append, List.cons.injEq, true_and, List.append_assoc] at he
      obtain ⟨rfl, ht⟩ := h he
      obtain ⟨rfl, rfl⟩ := ih ht
      exact ⟨rfl, rfl⟩

theorem length_list (write : A → List Bool) (xs : List A) :
    (list write xs).length = 1 + (xs.map fun x => 1 + (write x).length).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [list_cons, List.length_cons, List.length_append, ih, List.map_cons, List.sum_cons]
    omega

theorem length_lists (write : A → List Bool) (width : Nat) (h : ∀ x, (write x).length = width)
    (xss : List (List A)) :
    (list (list write) xss).length = 1 + 2 * xss.length + xss.flatten.length * (1 + width) := by
  have hw (xs : List A) : (list write xs).length = 1 + xs.length * (1 + width) := by
    rw [length_list]
    simp only [h, List.map_const', List.sum_replicate_nat]
  induction xss with
  | nil => simp
  | cons xs xss ih =>
    simp only [list_cons, List.length_cons, List.length_append, hw, ih, List.flatten_cons,
      Nat.add_mul, Nat.mul_succ]
    omega

end QLDPCEncoding.BitListing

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

theorem listWithWork_length_le (write : A → Counted (List Bool)) (xs : List A) :
    (listWithWork write xs).value.length ≤ (listWithWork write xs).work := by
  simp only [listWithWork,reverseInto_spec,List.length_append,List.length_reverse,
    List.length_singleton]
  omega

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

namespace QLDPCEncoding.BitListing

variable {W : Type} {n : ℕ}

/-- A physical address in least-significant-bit first order. -/
def wire (address : W ≃ Fin n) (x : W) : Counted (List Bool) :=
  let w := Nat.clog 2 n
  let b : BitVec w := BitVec.ofNatLT (address x).val
    ((address x).isLt.trans_le ((Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mp le_rfl))
  ⟨List.ofFn fun i : Fin w => b[i.val], w⟩

theorem wire_width (address : W ≃ Fin n) (x : W) :
    (wire address x).value.length = Nat.clog 2 n := by simp [wire]

theorem wire_code (address : W ≃ Fin n) :
    IsPrefixCode (fun x => (wire address x).value) := by
  apply prefixCode_of_fixed_width _ (wire_width address)
  intro x y he
  let b (p : W) : BitVec (Nat.clog 2 n) := BitVec.ofNatLT (address p).val
    ((address p).isLt.trans_le ((Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mp le_rfl))
  have eq : b x = b y := by
    apply BitVec.eq_of_getElem_eq_iff.mpr
    intro i hi
    have h := congrArg (fun l : List Bool => l[i]?) he
    change (List.ofFn fun j : Fin (Nat.clog 2 n) => (b x)[j.val])[i]? =
      (List.ofFn fun j : Fin (Nat.clog 2 n) => (b y)[j.val])[i]? at h
    simpa [List.getElem?_eq_getElem,hi] using h
  have hnat := congrArg BitVec.toNat eq
  exact address.injective (Fin.ext hnat)

def gate (address : W ≃ Fin n) (g : CNOT W) : Counted (List Bool) :=
  concatWithWork (wire address g.control) (wire address g.target)

theorem gate_code (address : W ≃ Fin n) :
    IsPrefixCode (fun g => (gate address g).value) := by
  simp only [gate,concatWithWork_value]
  refine IsPrefixCode.comp (prefixCode_pair (wire_code address) (wire_code address))
    (f := fun g : CNOT W => (g.control,g.target)) ?_
  rintro ⟨a,b,h⟩ ⟨a',b',h'⟩ he
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
  rfl

def layered {U : Type} (write : U → Counted (List Bool)) (layers : List (List U)) :=
  listWithWork (listWithWork write) layers

theorem layered_code {U : Type} (write : U → Counted (List Bool))
    (h : IsPrefixCode (fun x => (write x).value)) :
    IsPrefixCode (fun x => (layered write x).value) := by
  simp only [layered,listWithWork_value]
  exact prefixCode_list (prefixCode_list h)

theorem layered_work {U : Type} (write : U → Counted (List Bool)) (width c : ℕ)
    (hw : ∀ x, (write x).value.length = width)
    (hc : ∀ x, (write x).work ≤ c*((write x).value.length+1)) (ls : List (List U)) :
    (layered write ls).work ≤ (c+8+8)*(1+2*ls.length+ls.flatten.length*(1+width)) := by
  apply (listWithWork_work_le _ ls (c+8) (fun xs _ =>
    (listWithWork_work_le write xs c (fun x _ => hc x)).trans
      (Nat.mul_le_mul_left _ (Nat.le_succ _)))).trans
  simp only [listWithWork_value]
  exact le_of_eq (congrArg ((c+8+8)*·) (length_lists _ width hw ls))

theorem gate_work (address : W ≃ Fin n) (ls : List (List (CNOT W))) :
    (layered (gate address) ls).work ≤ 26*(1+2*ls.length+ls.flatten.length*(1+2*Nat.clog 2 n)) := by
  apply layered_work _ _ 10
  · intro g
    simp [gate,wire_width,two_mul]
  · intro g
    exact concatWithWork_work_le _ _ 1 (by simp [wire_width]; exact Nat.le_succ _)
      (by simp [wire_width]; exact Nat.le_succ _)

theorem rows_work (address : W ≃ Fin n) (rows : List (List W)) (d : ℕ)
    (h : ∀ row ∈ rows, row.length ≤ d) :
    (layered (wire address) rows).work ≤
      17*(1+2*rows.length+rows.length*d*(1+Nat.clog 2 n)) := by
  have ha : rows.flatten.length ≤ rows.length*d := by
    induction rows with
    | nil => simp
    | cons x xs ih =>
      rw [List.flatten_cons,List.length_append,List.length_cons,Nat.succ_mul,add_comm]
      exact Nat.add_le_add (ih (fun y hy => h y (List.mem_cons_of_mem _ hy))) (h x (by simp))
  apply (layered_work _ _ 1 (wire_width address)
    (fun x => by rw [wire_width,one_mul]; exact Nat.le_succ _) rows).trans
  gcongr

end QLDPCEncoding.BitListing
