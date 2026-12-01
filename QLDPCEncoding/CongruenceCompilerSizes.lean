import QLDPCEncoding.BinaryCardinalityWork
import QLDPCEncoding.CongruenceCheckIndexWork

/-!
# Preparing the sizes of packed group and check indices

Build the group cardinality as a binary word. Store the intermediate
check sizes along with the total, so the reader can reuse the divisors.
-/

namespace QLDPCEncoding.CongruenceSeed.SLThreeAddress

open BinaryWordWork

private theorem seedShift (t : ℕ) : t <<< 3 = 8 * t := by
  rw [Nat.shiftLeft_eq]
  omega

def extensionCardinalityWithWork (k t : ℕ) : Counted ℕ :=
  let exponent := k + (t <<< 3)
  let result := powerOfTwoWithWork exponent
  ⟨result.value, result.work + 16 * (exponent + 1)⟩

theorem extensionCardinalityWithWork_value (k t : ℕ) :
    (extensionCardinalityWithWork k t).value = 2 ^ (k + 8 * t) := by
  simp only [extensionCardinalityWithWork, powerOfTwoWithWork_value, seedShift]

theorem extensionCardinalityWithWork_work_le {a k t : ℕ} (hk : k ≤ a * 2 ^ (8 * t)) :
    (extensionCardinalityWithWork k t).work ≤ (2056 * (a + 1) ^ 3) * (2 ^ (8 * t)) ^ 3 := by
  let exponent := k + (t <<< 3)
  let h := 2 ^ (8 * t)
  have he : exponent + 1 ≤ (a + 1) * h := by
    rw [show exponent + 1 = k + (8 * t + 1) by dsimp only [exponent]; rw [seedShift, Nat.add_assoc],
      Nat.add_mul, Nat.one_mul]
    exact Nat.add_le_add hk Nat.lt_two_pow_self
  have hw := powerOfTwoWithWork_work_le exponent
  have hl : exponent + 1 ≤ (exponent + 1) ^ 3 := Nat.le_self_pow (by decide) _
  calc
    _ = (powerOfTwoWithWork exponent).work + 16 * (exponent + 1) := rfl
    _ ≤ 2056 * (exponent + 1) ^ 3 := by omega
    _ ≤ 2056 * ((a + 1) * h) ^ 3 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left he 3)
    _ = _ := by rw [Nat.mul_pow, Nat.mul_assoc]

/-- Checked sizes for the column, row, and corner splits. -/
structure CheckRowSizes (c d g : ℕ) where
  column : ℕ
  row : ℕ
  total : ℕ
  column_eq : column = d * g
  row_eq : row = c * column
  total_eq : total = 2 * row

namespace CheckRowSizes

def reference (c d g : ℕ) : CheckRowSizes c d g :=
  ⟨d * g, c * (d * g), 2 * (c * (d * g)), rfl, rfl, rfl⟩

theorem eq_reference {c d g : ℕ} (sizes : CheckRowSizes c d g) : sizes = reference c d g := by
  obtain ⟨column, row, total, hc, hr, ht⟩ := sizes
  subst column
  subst row
  subst total
  rfl

/-- Compute each product in binary and keep the results together. -/
def prepareWithWork (c d g : ℕ) : Counted (CheckRowSizes c d g) :=
  let column := multiplyNatWithWork d g
  let row := multiplyNatWithWork c column.value
  let total := multiplyNatWithWork 2 row.value
  ⟨⟨column.value, row.value, total.value, multiplyNatWithWork_value d g,
    multiplyNatWithWork_value c column.value, multiplyNatWithWork_value 2 row.value⟩,
    column.work + row.work + total.work + 12⟩

theorem prepareWithWork_work_le {c d g w : ℕ} (ht : 2 < 2 ^ w)
    (hc : c < 2 ^ w) (hd : d < 2 ^ w) (hg : g < 2 ^ w)
    (hColumn : d * g < 2 ^ w) (hRow : c * (d * g) < 2 ^ w) :
    (prepareWithWork c d g).work ≤ 360 * (w + 1) ^ 2 + 12 := by
  let column := multiplyNatWithWork d g
  let row := multiplyNatWithWork c column.value
  let total := multiplyNatWithWork 2 row.value
  let K := 120 * (w + 1) ^ 2
  have hcw : column.work ≤ K := multiplyNatWithWork_work_le_of_fits hd hg
  have hcol : column.value < 2 ^ w := by
    simpa only [column, multiplyNatWithWork_value] using hColumn
  have hrw : row.work ≤ K := multiplyNatWithWork_work_le_of_fits hc hcol
  have hrow : row.value < 2 ^ w := by
    simpa only [row, column, multiplyNatWithWork_value] using hRow
  have htw : total.work ≤ K := multiplyNatWithWork_work_le_of_fits ht hrow
  change column.work + row.work + total.work + 12 ≤ _
  calc
    _ ≤ K + K + K + 12 := Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add hcw hrw) htw) _
    _ = _ := by dsimp only [K]; ring

variable {C D : Type} {c d g k t : ℕ}

/-- Use the stored cardinalities as the divisors in the three binary splits. -/
def ordinals (u : Fin c ≃ C) (v : Fin d ≃ D) (hg : g = 2 ^ (k + 8 * t))
    (sizes : CheckRowSizes c d g) : IndexedEntries (Bool × Face C D (ExtensionAddress k t)) :=
  ⟨sizes.total, fun i => do
    let corner ← splitMeasuredWithWork (m := 2) (n := sizes.row) (i.cast sizes.total_eq)
    let row ← splitMeasuredWithWork (m := c) (n := sizes.column) (corner.2.cast sizes.row_eq)
    let column ← splitMeasuredWithWork (m := d) (n := g) (row.2.cast sizes.column_eq)
    let address ← extensionOrdinalWithWork (k := k) (t := t) (column.2.cast hg)
    ⟨(finTwoEquiv corner.1, u row.1, v column.1, address), 8⟩⟩

attribute [local irreducible] splitProductOrdinalWithWork

theorem ordinals_reference (u : Fin c ≃ C) (v : Fin d ≃ D)
    (hg : g = 2 ^ (k + 8 * t)) (sizes : CheckRowSizes c d g) :
    ordinals (k := k) (t := t) u v hg sizes =
      ⟨2 * (c * (d * 2 ^ (k + 8 * t))), checkOrdinalWithWork (k := k) (t := t) u v⟩ := by
  subst g
  rw [sizes.eq_reference]
  dsimp only [ordinals, reference]
  refine congrArg (IndexedEntries.mk (2 * (c * (d * 2 ^ (k + 8 * t))))) ?_
  funext i
  simp only [checkOrdinalWithWork, Fin.cast_refl, id_eq]

end CheckRowSizes

end QLDPCEncoding.CongruenceSeed.SLThreeAddress
