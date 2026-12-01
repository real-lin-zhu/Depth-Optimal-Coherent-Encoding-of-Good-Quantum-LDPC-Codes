import QLDPCEncoding.CongruenceCompilerSizes

/-!
# Preparing seed cardinalities

The row builder, the elimination state, and the arithmetic tables
share the seed order and the number of seed edges.
-/

namespace QLDPCEncoding.CongruenceSeed.SLThreeAddress

open BinaryWordWork

structure SeedSizes (a t : ℕ) where
  order : ℕ
  edges : ℕ
  order_eq : order = 2 ^ (8 * t)
  edges_eq : edges = a * order

namespace SeedSizes

variable {a t : ℕ}

def reference (a t : ℕ) : SeedSizes a t :=
  ⟨2 ^ (8 * t), a * 2 ^ (8 * t), rfl, rfl⟩

theorem eq_reference (sizes : SeedSizes a t) : sizes = reference a t := by
  obtain ⟨order, edges, ho, he⟩ := sizes
  subst order
  subst edges
  rfl

theorem edges_reference (sizes : SeedSizes a t) : sizes.edges = a * 2 ^ (8 * t) :=
  sizes.edges_eq.trans (congrArg (a * ·) sizes.order_eq)

def prepareWithWork (a t : ℕ) : Counted (SeedSizes a t) :=
  let order := extensionCardinalityWithWork 0 t
  let edges := multiplyNatWithWork a order.value
  ⟨⟨order.value, edges.value, by rw [extensionCardinalityWithWork_value, Nat.zero_add],
    multiplyNatWithWork_value _ _⟩, order.work + edges.work + 8⟩

theorem prepareWithWork_value (a t : ℕ) : (prepareWithWork a t).value = reference a t :=
  (prepareWithWork a t).value.eq_reference

def workConstant (a : ℕ) : ℕ := 2064 + 120 * (a + 2) ^ 2

theorem prepareWithWork_polynomial (a t : ℕ) :
    (prepareWithWork a t).work ≤ workConstant a * (2 ^ (8 * t)) ^ 3 := by
  let h := 2 ^ (8 * t)
  let w := (a + 1) * h
  let order := extensionCardinalityWithWork 0 t
  have hp : 0 < h := Nat.pow_pos (by decide)
  have hFit {x : ℕ} (hx : x ≤ w) : x < 2 ^ w := hx.trans_lt Nat.lt_two_pow_self
  have ha : a ≤ w := (Nat.le_succ _).trans (Nat.le_mul_of_pos_right _ hp)
  have ho : order.value ≤ w := by
    rw [show order.value = h by simp only [order, h, extensionCardinalityWithWork_value, Nat.zero_add]]
    exact Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
  have hs : w + 1 ≤ (a + 2) * h := by
    rw [show a + 2 = a + 1 + 1 by rfl, Nat.add_mul, Nat.one_mul]
    exact Nat.add_le_add_left hp _
  have hm : (multiplyNatWithWork a order.value).work ≤ (120 * (a + 2) ^ 2) * h ^ 3 := calc
    _ ≤ 120 * (w + 1) ^ 2 := multiplyNatWithWork_work_le_of_fits (hFit ha) (hFit ho)
    _ ≤ 120 * ((a + 2) * h) ^ 2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hs 2)
    _ = (120 * (a + 2) ^ 2) * h ^ 2 := by rw [Nat.mul_pow, Nat.mul_assoc]
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hp (by decide))
  have hOrder : order.work ≤ 2056 * h ^ 3 := by
    simpa only [order, h, Nat.zero_add, one_pow, Nat.mul_one] using
      (extensionCardinalityWithWork_work_le (a := 0) (k := 0) (t := t) (Nat.zero_le _))
  change order.work + (multiplyNatWithWork a order.value).work + 8 ≤ _
  calc
    _ ≤ 2056 * h ^ 3 + (120 * (a + 2) ^ 2) * h ^ 3 + 8 * h ^ 3 :=
      Nat.add_le_add (Nat.add_le_add hOrder hm) (Nat.le_mul_of_pos_right _ (Nat.pow_pos hp))
    _ = _ := by unfold workConstant; ring

def checkWorkConstant (c : ℕ) : ℕ := 360 * (c + 4) ^ 2 + 12

theorem prepareChecksWithWork_polynomial (sizes : SeedSizes a t) (c : ℕ) :
    (CheckRowSizes.prepareWithWork c 1 sizes.order).work ≤ checkWorkConstant c * (2 ^ (8 * t)) ^ 2 := by
  rw [sizes.order_eq]
  let h := 2 ^ (8 * t)
  let w := (c + 3) * h
  have hp : 0 < h := Nat.pow_pos (by decide)
  have hFit {x : ℕ} (hx : x ≤ c + 3) : x < 2 ^ w :=
    (hx.trans (Nat.le_mul_of_pos_right _ hp)).trans_lt Nat.lt_two_pow_self
  have ho : h < 2 ^ w := (Nat.le_mul_of_pos_left h (by omega : 0 < c + 3)).trans_lt Nat.lt_two_pow_self
  have hr : c * (1 * h) < 2 ^ w := by
    rw [Nat.one_mul]
    exact (Nat.mul_le_mul_right h (Nat.le_add_right c 3)).trans_lt Nat.lt_two_pow_self
  have hs : w + 1 ≤ (c + 4) * h := by
    rw [show c + 4 = c + 3 + 1 by rfl, Nat.add_mul, Nat.one_mul]
    exact Nat.add_le_add_left hp _
  calc
    _ ≤ 360 * (w + 1) ^ 2 + 12 := CheckRowSizes.prepareWithWork_work_le
      (hFit (by omega)) (hFit (Nat.le_add_right c 3)) (hFit (by omega)) ho (by simpa only [Nat.one_mul] using ho) hr
    _ ≤ 360 * ((c + 4) * h) ^ 2 + 12 * h ^ 2 :=
      Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hs 2)) (Nat.le_mul_of_pos_right _ (Nat.pow_pos hp))
    _ = _ := by unfold checkWorkConstant; ring

/-- Split a seed edge index using the stored order as divisor. -/
def splitEdgeWithWork (sizes : SeedSizes a t) (i : Fin (a * 2 ^ (8 * t))) :
    Counted (Fin a × Ordinal t) :=
  let split := splitMeasuredWithWork (m := a) (n := sizes.order)
    (i.cast (congrArg (a * ·) sizes.order_eq.symm))
  ⟨(split.value.1, split.value.2.cast sizes.order_eq), split.work⟩

theorem splitEdgeWithWork_eq (sizes : SeedSizes a t) (i : Fin (a * 2 ^ (8 * t))) :
    sizes.splitEdgeWithWork i = splitMeasuredWithWork i := by
  rw [sizes.eq_reference]
  rfl

/-- Join a seed edge using both stored cardinalities. -/
def joinEdgeWithWork (sizes : SeedSizes a t) (i : Fin a) (j : Ordinal t) :
    Counted (Fin (a * 2 ^ (8 * t))) :=
  Fin.cast (congrArg (a * ·) sizes.order_eq) <$>
    joinMeasuredUsingSizeWithWork sizes.edges sizes.edges_eq i (j.cast sizes.order_eq.symm)

theorem joinEdgeWithWork_eq (sizes : SeedSizes a t) (i : Fin a) (j : Ordinal t) :
    sizes.joinEdgeWithWork i j = joinMeasuredWithWork i j := by
  rw [sizes.eq_reference]
  rfl

end SeedSizes

end QLDPCEncoding.CongruenceSeed.SLThreeAddress
