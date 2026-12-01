import QLDPCEncoding.CongruencePackedArithmetic
import QLDPCEncoding.Counted

/-!
# Comparing packed extension addresses

Scan the two operands in the order of their dual and seed bits.
The comparison uses only the bits of those operands.
-/

namespace QLDPCEncoding.CongruenceSeed.SLThreeAddress.PackedArithmetic

open BinaryWordWork

variable {k t : ℕ}

private def andStep (result : Counted Bool) (test : Bool) : Counted Bool :=
  ⟨result.value && test, result.work + 3⟩

private theorem andFold_spec (tests : List Bool) (result : Counted Bool) :
    tests.foldl andStep result = ⟨result.value && tests.all id, result.work + 3 * tests.length⟩ := by
  induction tests generalizing result with
  | nil => cases result; simp
  | cons bit tests ih =>
    rw [List.foldl_cons, ih]
    simp only [andStep, List.all_cons, id_eq, Bool.and_assoc, List.length_cons, Nat.mul_succ, Nat.add_assoc]
    congr 1
    omega

private def allBitTestsWithWork {n : ℕ} (read : Fin n → Counted Bool) : Counted Bool :=
  let tests := Counted.listOfFnWithWork read
  let result := tests.value.foldl andStep ⟨true, 1⟩
  ⟨result.value, tests.work + result.work⟩

private theorem allBitTestsWithWork_value {n : ℕ} (read : Fin n → Counted Bool) :
    (allBitTestsWithWork read).value = true ↔ ∀ i, (read i).value = true := by
  simp only [allBitTestsWithWork, andFold_spec, Counted.listOfFnWithWork_value, Bool.true_and,
    List.ofFn_eq_map, List.all_map, Function.comp_apply, id_eq, List.all_eq_true, List.mem_finRange, true_implies]

private theorem allBitTestsWithWork_work_le {n : ℕ} (read : Fin n → Counted Bool) (h : ∀ i, (read i).work ≤ 4) :
    (allBitTestsWithWork read).work ≤ (n + 1) * (4 + ordinalReadWork 0 n) + 3 * n + 1 := by
  simp only [allBitTestsWithWork, andFold_spec, Counted.listOfFnWithWork_value, List.length_ofFn]
  exact (Nat.add_le_add_right (Counted.listOfFnWithWork_work_le_read read 4 h) _).trans_eq (by omega)

/-- Compare both fields with binary cursors and counted reductions. -/
def addressEquality (x y : ExtensionAddress k t) : Counted Bool :=
  let dual := allBitTestsWithWork (fun i : Fin k =>
    ⟨decide (addressBits x (.inl i) = addressBits y (.inl i)), 4⟩)
  let seed := allBitTestsWithWork (fun i : Fin (8 * t) =>
    ⟨decide (addressBits x (.inr i) = addressBits y (.inr i)), 4⟩)
  ⟨dual.value && seed.value, dual.work + seed.work + 2⟩

theorem addressEquality_value (x y : ExtensionAddress k t) :
    (addressEquality x y).value = decide (x = y) := by
  apply Bool.eq_iff_iff.mpr
  simp only [addressEquality, Bool.and_eq_true, allBitTestsWithWork_value, decide_eq_true_eq]
  constructor
  · rintro ⟨hDual, hSeed⟩
    apply addressBits_injective
    funext j
    cases j with
    | inl i => exact hDual i
    | inr i => exact hSeed i
  · rintro rfl
    exact ⟨fun _ => rfl, fun _ => rfl⟩

theorem addressEquality_work_le (x y : ExtensionAddress k t) :
    (addressEquality x y).work ≤
      (k + 8 * t + 2) * (4 + ordinalReadWork 0 (k + 8 * t)) + 3 * (k + 8 * t) + 4 := by
  let W := 4 + ordinalReadWork 0 (k + 8 * t)
  have hControl {n : ℕ} (hn : n ≤ k + 8 * t) (read : Fin n → Counted Bool) (h : ∀ i, (read i).work ≤ 4) :
      (allBitTestsWithWork read).work ≤ (n + 1) * W + 3 * n + 1 :=
    (allBitTestsWithWork_work_le read h).trans
      (Nat.add_le_add_right (Nat.add_le_add_right
        (Nat.mul_le_mul_left _ (Nat.add_le_add_left (ordinalReadWork_mono 0 hn) _)) _) _)
  unfold addressEquality
  calc
    _ ≤ ((k + 1) * W + 3 * k + 1) + ((8 * t + 1) * W + 3 * (8 * t) + 1) + 2 :=
      Nat.add_le_add_right (Nat.add_le_add (hControl (Nat.le_add_right ..) _ (fun _ => Nat.le_refl _))
        (hControl (Nat.le_add_left ..) _ (fun _ => Nat.le_refl _))) _
    _ = _ := by dsimp only [W]; ring

def addressEqualityWorkConstant (a : ℕ) : ℕ :=
  (a + 3) * (4 + 1600 * (a + 2) ^ 2) + 3 * (a + 1) + 4

theorem addressEquality_work_le_polynomial {a : ℕ} (hk : k ≤ a * 2 ^ (8 * t)) (x y : ExtensionAddress k t) :
    (addressEquality x y).work ≤ addressEqualityWorkConstant a * (2 ^ (8 * t)) ^ 2 := by
  let h := 2 ^ (8 * t)
  let w := k + 8 * t
  let Q := 1600 * (a + 2) ^ 2
  have hh : 0 < h := Nat.pow_pos (by decide)
  have hSquare : h ≤ h ^ 2 := Nat.le_self_pow (by decide) _
  have hw : w ≤ (a + 1) * h := by
    rw [Nat.add_mul, Nat.one_mul]
    exact Nat.add_le_add hk Nat.lt_two_pow_self.le
  have hSize : w + 2 ≤ (a + 3) * h := by
    rw [show a + 3 = (a + 1) + 2 by omega, Nat.add_mul]
    exact Nat.add_le_add hw (Nat.le_mul_of_pos_right _ hh)
  have hWidth : (ordinalWidthWithWork w).value + 1 ≤ (a + 2) * (8 * t + 1) :=
    ordinalWidthWithWork_le_scaledPow hw
  have hRead : ordinalReadWork 0 w ≤ Q * h := calc
    _ ≤ 1600 * ((ordinalWidthWithWork w).value + 1) ^ 2 := ordinalReadWork_width_le w
    _ ≤ 1600 * ((a + 2) * (8 * t + 1)) ^ 2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hWidth 2)
    _ = Q * (8 * t + 1) ^ 2 := by dsimp only [Q]; ring
    _ ≤ _ := Nat.mul_le_mul_left _ (seedWidth_sq_le t)
  have hVisit : 4 + ordinalReadWork 0 w ≤ (4 + Q) * h := by
    rw [Nat.add_mul]
    exact Nat.add_le_add (Nat.le_mul_of_pos_right _ hh) hRead
  calc
    _ ≤ (w + 2) * (4 + ordinalReadWork 0 w) + 3 * w + 4 := addressEquality_work_le x y
    _ ≤ ((a + 3) * h) * ((4 + Q) * h) + 3 * ((a + 1) * h ^ 2) + 4 * h ^ 2 :=
      Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul hSize hVisit)
        (Nat.mul_le_mul_left _ (hw.trans (Nat.mul_le_mul_left _ hSquare))))
        (Nat.le_mul_of_pos_right _ (Nat.pow_pos hh))
    _ = _ := by dsimp only [Q, addressEqualityWorkConstant]; ring

end QLDPCEncoding.CongruenceSeed.SLThreeAddress.PackedArithmetic
