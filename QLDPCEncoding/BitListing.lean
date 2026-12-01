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

theorem length_list_le (write : A → List Bool) (xs : List A) (width : Nat)
    (h : ∀ x ∈ xs, (write x).length ≤ width) :
    (list write xs).length ≤ 1 + xs.length * (1 + width) := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have hx := h x (List.mem_cons_self ..)
    have ht := ih (fun y hy => h y (List.mem_cons_of_mem x hy))
    simp only [list_cons, List.length_cons, List.length_append, Nat.succ_mul]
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
