import QLDPCEncoding.CongruencePackedArithmetic

/-!
# Reading a group address from an ordinal

A measured cursor reads the seed bits at the low positions and the dual
bits at the high positions. Binary addition computes the dual positions.
The two fields use the same counted packing as arithmetic results.
-/

namespace QLDPCEncoding.CongruenceSeed.SLThreeAddress

open BinaryKernelElimination BinaryWordWork PackedArithmetic

variable {k t : ℕ}

private def ordinalBitReadWork (k t : ℕ) : ℕ := 4 * (k + 8 * t + 1)

private def readOrdinalBit (i : Fin (2 ^ (k + 8 * t))) : AddressBit k t → Counted Bit
  | .inl j =>
    let p := joinSumWithWork (.inr j : Fin (8 * t) ⊕ Fin k)
    ⟨if i.val.testBit p.value.val then 1 else 0, p.work + ordinalBitReadWork k t⟩
  | .inr j => ⟨if i.val.testBit j.val then 1 else 0, ordinalBitReadWork k t⟩

private theorem ordinalDual (i : Fin (2 ^ (k + 8 * t))) (j : Fin k) :
    (extensionOrdinal k t i).1[j.val] =
      (⟨i.val / 2 ^ (8 * t) / 2 ^ j.val % 2, Nat.mod_lt _ (by decide)⟩ : Fin 2) := by
  change (Vector.ofFn fun q : Fin k =>
    (⟨i.val / 2 ^ (8 * t) / 2 ^ q.val % 2, Nat.mod_lt _ (by decide)⟩ : Fin 2))[j.val] = _
  rw [Vector.getElem_ofFn]

private theorem readOrdinalBit_value (i : Fin (2 ^ (k + 8 * t))) (p : AddressBit k t) :
    (readOrdinalBit i p).value = addressBits (extensionOrdinal k t i) p := by
  cases p with
  | inl j =>
    let p := joinSumWithWork (.inr j : Fin (8 * t) ⊕ Fin k)
    have hpos : p.value.val = 8 * t + j.val :=
      congrArg Fin.val (joinSumWithWork_value (.inr j : Fin (8 * t) ⊕ Fin k))
    change (if i.val.testBit p.value.val then (1 : Bit) else 0) = (extensionOrdinal k t i).1[j.val]
    rw [hpos, ordinalDual i j]
    apply Fin.ext
    change (((if i.val.testBit (8 * t + j.val) then 1 else 0 : Fin 2)) : ℕ) =
      i.val / 2 ^ (8 * t) / 2 ^ j.val % 2
    rw [Nat.add_comm (8 * t) j.val, ← Nat.testBit_div_two_pow, Nat.testBit_eq_decide_div_mod_eq]
    by_cases h : i.val / 2 ^ (8 * t) / 2 ^ j.val % 2 = 1
    · simp [h]
    · have h0 : i.val / 2 ^ (8 * t) / 2 ^ j.val % 2 = 0 := by
        have hb := Nat.mod_lt (i.val / 2 ^ (8 * t) / 2 ^ j.val) (by decide : 0 < 2)
        omega
      simp [h0]
  | inr j =>
    change (if i.val.testBit j.val then (1 : Bit) else 0) =
      if (i.val % 2 ^ (8 * t)).testBit j.val then 1 else 0
    simp only [Nat.testBit_mod_two_pow, j.isLt, decide_true, Bool.true_and]

/-- Read and pack both fields of a group ordinal. -/
def extensionOrdinalWithWork (i : Fin (2 ^ (k + 8 * t))) : Counted (ExtensionAddress k t) :=
  addressFromBitsWithWork (readOrdinalBit i)

theorem extensionOrdinalWithWork_value (i : Fin (2 ^ (k + 8 * t))) :
    (extensionOrdinalWithWork i).value = extensionOrdinal k t i := by
  apply addressBits_injective
  rw [extensionOrdinalWithWork, addressBits_fromBitsWithWork]
  exact funext (readOrdinalBit_value i)

/-- The field reads, additions for high positions, and packing work. -/
def extensionOrdinalWorkBound (k t : ℕ) : ℕ :=
  let w := (ordinalWidthWithWork (8 * t + k)).value + 1
  (k + 8 * t) * ordinalBitReadWork k t + k * (60 * w ^ 2) + addressPackingWork k t

theorem extensionOrdinalWithWork_work_le (i : Fin (2 ^ (k + 8 * t))) :
    (extensionOrdinalWithWork i).work ≤ extensionOrdinalWorkBound k t := by
  let w := (ordinalWidthWithWork (8 * t + k)).value + 1
  let R := ordinalBitReadWork k t
  have hDual : (∑ j : Fin k, (readOrdinalBit i (.inl j)).work) ≤ k * (60 * w ^ 2 + R) := calc
    _ ≤ ∑ _j : Fin k, (60 * w ^ 2 + R) := Finset.sum_le_sum fun j _ =>
      Nat.add_le_add_right (joinSumWithWork_work_le_width (.inr j : Fin (8 * t) ⊕ Fin k)) R
    _ = _ := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, Nat.nsmul_eq_mul]
  have hSeed : (∑ j : Fin (8 * t), (readOrdinalBit i (.inr j)).work) = (8 * t) * R := by
    simp only [readOrdinalBit, Finset.sum_const, Finset.card_univ, Fintype.card_fin, Nat.nsmul_eq_mul, R]
  have hSum := addressFromBitsWithWork_work_le_sum (readOrdinalBit i)
  rw [Fintype.sum_sum_type, hSeed] at hSum
  calc
    _ ≤ k * (60 * w ^ 2 + R) + (8 * t) * R + addressPackingWork k t :=
      hSum.trans (Nat.add_le_add_right (Nat.add_le_add_right hDual _) _)
    _ = _ := by
      change _ = (k + 8 * t) * R + k * (60 * w ^ 2) + addressPackingWork k t
      ring

def extensionOrdinalWorkConstant (a : ℕ) : ℕ :=
  (a + 1) * (4 * (a + 2)) + a * (60 * (a + 2) ^ 2) + addressPackingConstant a

theorem extensionOrdinalWorkBound_polynomial {a : ℕ} (hk : k ≤ a * 2 ^ (8 * t)) :
    extensionOrdinalWorkBound k t ≤ extensionOrdinalWorkConstant a * (2 ^ (8 * t)) ^ 2 := by
  let h := 2 ^ (8 * t)
  let s := 8 * t
  let w := (ordinalWidthWithWork (s + k)).value + 1
  have hp : 0 < h := Nat.pow_pos (by decide)
  have hsize : k + s ≤ (a + 1) * h := by
    rw [Nat.add_mul, Nat.one_mul]
    exact Nat.add_le_add hk Nat.lt_two_pow_self.le
  have hr : ordinalBitReadWork k t ≤ (4 * (a + 2)) * h := calc
    _ ≤ 4 * ((a + 1) * h + h) := Nat.mul_le_mul_left _ (Nat.add_le_add hsize hp)
    _ = _ := by ring
  have hcap : s + k ≤ (a + 1) * 2 ^ s := (Nat.add_comm s k).le.trans hsize
  have hw : w ^ 2 ≤ (a + 2) ^ 2 * h := calc
    _ ≤ ((a + 2) * (s + 1)) ^ 2 := Nat.pow_le_pow_left (ordinalWidthWithWork_le_scaledPow hcap) 2
    _ = (a + 2) ^ 2 * (s + 1) ^ 2 := Nat.mul_pow ..
    _ ≤ _ := Nat.mul_le_mul_left _ (seedWidth_sq_le t)
  calc
    _ ≤ ((a + 1) * h) * ((4 * (a + 2)) * h) + (a * h) * (60 * ((a + 2) ^ 2 * h)) +
        addressPackingConstant a * h ^ 2 :=
      Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul hsize hr)
        (Nat.mul_le_mul hk (Nat.mul_le_mul_left _ hw))) (addressPackingWork_quadratic hk)
    _ = _ := by unfold extensionOrdinalWorkConstant; ring

/-- Use the binary reader for the forward direction of the address order. -/
def binaryExtensionOrdinal (k t : ℕ) : Fin (2 ^ (k + 8 * t)) ≃ ExtensionAddress k t where
  toFun i := (extensionOrdinalWithWork i).value
  invFun := (extensionOrdinal k t).symm
  left_inv i := (congrArg (extensionOrdinal k t).symm (extensionOrdinalWithWork_value i)).trans
    (Equiv.symm_apply_apply _ _)
  right_inv x := (extensionOrdinalWithWork_value ((extensionOrdinal k t).symm x)).trans
    (Equiv.apply_symm_apply _ _)

theorem binaryExtensionOrdinal_eq (k t : ℕ) : binaryExtensionOrdinal k t = extensionOrdinal k t :=
  Equiv.ext extensionOrdinalWithWork_value

end QLDPCEncoding.CongruenceSeed.SLThreeAddress
