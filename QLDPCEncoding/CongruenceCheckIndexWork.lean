import QLDPCEncoding.BinaryIndexWork
import QLDPCEncoding.CongruenceBinaryAddressWork
import QLDPCEncoding.OrderedNativeChecks

/-!
# Decoding check-row indices

Split the corner, the two local basis indices, and the packed group
address. Each split measures and copies its operands before binary
division. The decoding retains the order of the reference lists.
-/

namespace QLDPCEncoding.CongruenceSeed.SLThreeAddress

open BinaryWordWork

variable {C D : Type} {c d k t : ℕ}

def checkOrdinalWithWork (u : Fin c ≃ C) (v : Fin d ≃ D)
    (i : Fin (2 * (c * (d * 2 ^ (k + 8 * t))))) :
    Counted (Bool × Face C D (ExtensionAddress k t)) := do
  let corner ← splitMeasuredWithWork (m := 2) (n := c * (d * 2 ^ (k + 8 * t))) i
  let row ← splitMeasuredWithWork (m := c) (n := d * 2 ^ (k + 8 * t)) corner.2
  let column ← splitMeasuredWithWork (m := d) (n := 2 ^ (k + 8 * t)) row.2
  let address ← extensionOrdinalWithWork (k := k) (t := t) column.2
  ⟨(finTwoEquiv corner.1, u row.1, v column.1, address), 8⟩

theorem checkOrdinalWithWork_value (u : Fin c ≃ C) (v : Fin d ≃ D)
    (i : Fin (2 * (c * (d * 2 ^ (k + 8 * t))))) :
    (checkOrdinalWithWork u v i).value =
      OrderedNativeChecks.checkOrder u v (extensionOrdinal k t) i := by
  simp only [checkOrdinalWithWork, Counted.bind_value, splitMeasuredWithWork_value,
    extensionOrdinalWithWork_value, OrderedNativeChecks.checkOrder, Equiv.trans_apply, Equiv.prodCongr_apply]
  rfl

/-- A common word width serves all three splits. -/
def checkIndexWorkBound (c d k t : ℕ) : ℕ :=
  let w := Nat.clog 2 (2 * c * d + 1) + (k + 8 * t)
  3 * (60 * (w + 1) ^ 2) + extensionOrdinalWorkBound k t + 8

attribute [local irreducible] splitProductOrdinalWithWork

theorem checkOrdinalWithWork_work_le (u : Fin c ≃ C) (v : Fin d ≃ D)
    (i : Fin (2 * (c * (d * 2 ^ (k + 8 * t))))) :
    (checkOrdinalWithWork u v i).work ≤ checkIndexWorkBound c d k t := by
  let g := 2 ^ (k + 8 * t)
  let b := Nat.clog 2 (2 * c * d + 1)
  let w := b + (k + 8 * t)
  let K := 60 * (w + 1) ^ 2
  let corner := splitMeasuredWithWork (m := 2) (n := c * (d * g)) i
  let row := splitMeasuredWithWork (m := c) (n := d * g) corner.value.2
  let column := splitMeasuredWithWork (m := d) (n := g) row.value.2
  let address := extensionOrdinalWithWork (k := k) (t := t) column.value.2
  have hg : 0 < g := Nat.pow_pos (by decide)
  have hcap : 2 * (c * (d * g)) < 2 ^ w := calc
    _ = (2 * c * d) * g := by ac_rfl
    _ < (2 ^ b) * g := Nat.mul_lt_mul_of_pos_right (Nat.le_pow_clog (by decide) _) hg
    _ = _ := (pow_add 2 b (k + 8 * t)).symm
  have hrow : c * (d * g) < 2 ^ w :=
    (Nat.le_mul_of_pos_left _ (by decide : 0 < 2)).trans_lt hcap
  have hc : 0 < c := Nat.pos_of_ne_zero fun hc => by
    simpa only [hc, Nat.zero_mul, Nat.mul_zero, Nat.not_lt_zero] using i.isLt
  have hcolumn : d * g < 2 ^ w := (Nat.le_mul_of_pos_left _ hc).trans_lt hrow
  have ha : corner.work ≤ K := splitMeasuredWithWork_work_le_of_fits (m := 2) (n := c * (d * g)) i hcap
  have hb : row.work ≤ K := splitMeasuredWithWork_work_le_of_fits (m := c) (n := d * g) corner.value.2 hrow
  have hh : column.work ≤ K := splitMeasuredWithWork_work_le_of_fits (m := d) (n := g) row.value.2 hcolumn
  have hx : address.work ≤ extensionOrdinalWorkBound k t :=
    extensionOrdinalWithWork_work_le (k := k) (t := t) column.value.2
  have combine (L E : ℕ) : L + (L + (L + (E + 8))) = 3 * L + E + 8 := by ring
  simp only [checkOrdinalWithWork, Counted.bind_work]
  change corner.work + (row.work + (column.work + (address.work + 8))) ≤ 3 * K + extensionOrdinalWorkBound k t + 8
  calc
    _ ≤ K + (K + (K + (extensionOrdinalWorkBound k t + 8))) :=
      Nat.add_le_add ha (Nat.add_le_add hb (Nat.add_le_add hh (Nat.add_le_add_right hx _)))
    _ = _ := combine _ _

def checkIndexWorkConstant (a c d : ℕ) : ℕ :=
  let width := Nat.clog 2 (2 * c * d + 1) + (a + 1)
  180 * width ^ 2 + extensionOrdinalWorkConstant a + 8

theorem checkIndexWorkBound_polynomial {a : ℕ} (hk : k ≤ a * 2 ^ (8 * t)) :
    checkIndexWorkBound c d k t ≤ checkIndexWorkConstant a c d * (2 ^ (8 * t)) ^ 2 := by
  let h := 2 ^ (8 * t)
  let b := Nat.clog 2 (2 * c * d + 1)
  let w := b + (k + 8 * t)
  let W := b + (a + 1)
  have hh : 0 < h := Nat.pow_pos (by decide)
  have ht : 8 * t + 1 ≤ h := Nat.lt_two_pow_self
  have hw : w + 1 ≤ W * h := calc
    _ = b + (k + (8 * t + 1)) := by dsimp only [w]; omega
    _ ≤ b * h + (a * h + h) :=
      Nat.add_le_add (Nat.le_mul_of_pos_right _ hh) (Nat.add_le_add hk ht)
    _ = _ := by dsimp only [W]; ring
  have hx : extensionOrdinalWorkBound k t ≤ extensionOrdinalWorkConstant a * h ^ 2 :=
    extensionOrdinalWorkBound_polynomial hk
  calc
    _ ≤ 3 * (60 * (W * h) ^ 2) + extensionOrdinalWorkConstant a * h ^ 2 + 8 * h ^ 2 :=
      Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
        (Nat.pow_le_pow_left hw 2))) hx) (Nat.le_mul_of_pos_right _ (Nat.pow_pos hh))
    _ = _ := by change _ = (180 * W ^ 2 + extensionOrdinalWorkConstant a + 8) * h ^ 2; ring

end QLDPCEncoding.CongruenceSeed.SLThreeAddress
