import QLDPCEncoding.CongruenceEnumerationWork
import QLDPCEncoding.CongruenceSeedGeneratorWork
import QLDPCEncoding.CongruenceTableWork

/-!
# Preparing the amplified extension generator addresses

The extension walk uses the ordinal of a seed generator or an evaluation
at an edge of the ordered seed basis. The counted generator table reads
these basis bits sequentially and uses the prepared binary arithmetic to
multiply and invert the fixed walk words.
-/

namespace QLDPCEncoding.CongruenceSeed.SLThreeAddress.Ordered

open BinaryKernelElimination PackedArithmetic

variable {a t d k m : ℕ} {A : Type}

private abbrev Labels (A : Type) (k m : ℕ) := Bool × (Fin (m + 1) × WalkPowerLabel (Bool × Bool × A) k)

private def zeroDualWithWork (n : ℕ) : Counted (Word n) :=
  Counted.vectorOfFnWithWork fun _ : Fin n => ⟨0, 1⟩

private theorem zeroDualWithWork_value (n : ℕ) :
    (zeroDualWithWork n).value = Vector.replicate n 0 := by
  rw [zeroDualWithWork, Counted.vectorOfFnWithWork_value]
  ext i hi
  simp

private abbrev zeroDualWorkConstant (a : ℕ) := (a + 1) * (1 + 2000 * (a + 1) ^ 2)

private theorem zeroDualWithWork_work_le {n a h : ℕ} (hh : 0 < h) (hn : n ≤ a * h) :
    (zeroDualWithWork n).work ≤ zeroDualWorkConstant a * h ^ 3 := by
  have hw : n + 1 ≤ (a + 1) * h := by rw [Nat.add_mul, Nat.one_mul]; omega
  have hp : 1 ≤ h ^ 2 := Nat.pow_pos hh
  calc
    _ ≤ (n + 1) * (1 + Counted.tableControlWork n) :=
      Counted.vectorOfFnWithWork_work_le _ 1 (fun _ => Nat.le_refl _)
    _ ≤ ((a + 1) * h) * (h ^ 2 + 2000 * ((a + 1) * h) ^ 2) :=
      Nat.mul_le_mul hw (Nat.add_le_add hp (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hw 2)))
    _ = _ := by unfold zeroDualWorkConstant; ring

private def copySeedWithWork (s : Ordinal t) : Counted (Ordinal t) :=
  BitVec.toFin <$> Counted.bitVecOfFnWithWork (fun i : Fin (8 * t) => ⟨s.val.testBit i.val, 1⟩)

private theorem copySeedWithWork_value (s : Ordinal t) : (copySeedWithWork s).value = s := by
  let read (i : Fin (8 * t)) : Counted Bool := ⟨s.val.testBit i.val, 1⟩
  have h : (Counted.bitVecOfFnWithWork read).value = BitVec.ofFin s := by
    apply BitVec.eq_of_getLsbD_eq_iff.mpr
    intro j hj
    exact Counted.bitVecOfFnWithWork_getLsbD read ⟨j, hj⟩
  change (Counted.bitVecOfFnWithWork read).value.toFin = s
  rw [h, BitVec.toFin_ofFin]

private theorem copySeedWithWork_work_le (s : Ordinal t) :
    (copySeedWithWork s).work ≤ 2021 * (8 * t + 1) ^ 3 :=
  Counted.bitVecOfFnWithWork_work_le _ 1 (fun _ => by
    change 1 ≤ 1 * (8 * t + 1) ^ 2
    rw [Nat.one_mul]
    exact Nat.pow_pos (Nat.succ_pos _))

private def zeroSeed (t : ℕ) : Ordinal t := ⟨0, Nat.pow_pos (by decide)⟩

private theorem zeroSeed_eq (t : ℕ) : zeroSeed t = 0 := by
  apply Fin.ext
  simp [zeroSeed]

private def generatorBaseWithWork (order : Fin a ≃ A) {n : ℕ}
    (evaluate : Fin a × Ordinal t → Counted (Word n)) (zeroDual : Word n) (s : A → Ordinal t)
    (i : Bool × Bool × A) : Counted (ExtensionAddress n t) :=
  let dual := if i.1 && i.2.1 then evaluate (order.symm i.2.2, zeroSeed t) else pure zeroDual
  let seed := copySeedWithWork (if i.1 && !i.2.1 then s i.2.2 else zeroSeed t)
  ⟨(dual.value, seed.value), dual.work + seed.work + 4⟩

private theorem generatorBaseWithWork_value (order : Fin a ≃ A)
    (data : State (a * 2 ^ (8 * t))) (evaluate : Fin a × Ordinal t → Counted (Word data.size))
    (heval : ∀ e, (evaluate e).value = evaluationAddress data e) (zeroDual : Word data.size)
    (hz : zeroDual = Vector.replicate data.size 0) (s : A → Ordinal t)
    (i : Bool × Bool × A) :
    (generatorBaseWithWork order evaluate zeroDual s i).value =
      lazyGeneratorAddress data (s ∘ order) (i.1, i.2.1, order.symm i.2.2) := by
  rcases i with ⟨active, useBasis, j⟩
  cases active with
  | false =>
    change (zeroDual, (copySeedWithWork (zeroSeed t)).value) =
      (Vector.replicate data.size 0, (ordinalEquiv t).symm 1)
    rw [copySeedWithWork_value, zeroSeed_eq, hz, ordinalEquiv_symm_one]
  | true =>
    cases useBasis with
    | false =>
      change (zeroDual, (copySeedWithWork (s j)).value) =
        (Vector.replicate data.size 0, s (order (order.symm j)))
      rw [copySeedWithWork_value, hz, Equiv.apply_symm_apply]
    | true =>
      change ((evaluate (order.symm j, zeroSeed t)).value, (copySeedWithWork (zeroSeed t)).value) =
        (evaluationAddress data (order.symm j, (ordinalEquiv t).symm 1), (ordinalEquiv t).symm 1)
      rw [copySeedWithWork_value, zeroSeed_eq, ordinalEquiv_symm_one, heval]

private theorem generatorBaseWithWork_work_le (order : Fin a ≃ A) {n : ℕ}
    (evaluate : Fin a × Ordinal t → Counted (Word n)) (zeroDual : Word n) (s : A → Ordinal t)
    (B : ℕ) (h : ∀ e, (evaluate e).work ≤ B) (i : Bool × Bool × A) :
    (generatorBaseWithWork order evaluate zeroDual s i).work ≤ B + 2021 * (8 * t + 1) ^ 3 + 4 := by
  let dual := if i.1 && i.2.1 then evaluate (order.symm i.2.2, zeroSeed t) else pure zeroDual
  have hd : dual.work ≤ B := by
    unfold dual
    split
    · exact h _
    · exact Nat.zero_le _
  exact Nat.add_le_add_right (Nat.add_le_add hd (copySeedWithWork_work_le _)) _

private abbrev Address (data : State (a * 2 ^ (8 * t))) := ExtensionAddress data.size t

/-- Fill the complete ordered generator table with the supplied address operations. -/
def generatorTableWithWork (order : Fin a ≃ A) (labels : Fin d ≃ Labels A k m)
    (data : State (a * 2 ^ (8 * t))) (s : A → Ordinal t)
    (mul : Address data → Address data → Counted (Address data))
    (inv : Address data → Counted (Address data)) : Counted (Labels A k m → Address data) := do
  let columns ← prepareBasisEvaluationWithWork data
  let zeroDual ← zeroDualWithWork data.size
  Counted.cacheOfFnWithWork labels
    (pairedAddressWithWork mul inv (generatorBaseWithWork order columns zeroDual s) k m)

theorem generatorTableWithWork_value (order : Fin a ≃ A) (labels : Fin d ≃ Labels A k m)
    (data : State (a * 2 ^ (8 * t))) (s : A → Ordinal t)
    (mul : Address data → Address data → Counted (Address data))
    (inv : Address data → Counted (Address data))
    (hm : ∀ x y, (mul x y).value = multiplyExtension data x y)
    (hi : ∀ x, (inv x).value = invertExtension data x) :
    (generatorTableWithWork order labels data s mul inv).value = amplifiedAddress order data s k m := by
  let columns := (prepareBasisEvaluationWithWork data).value
  let zeroDual := (zeroDualWithWork data.size).value
  have hbase : (fun x => (generatorBaseWithWork order columns zeroDual s x).value) =
      fun i : Bool × Bool × A => lazyGeneratorAddress data (s ∘ order) (i.1, i.2.1, order.symm i.2.2) :=
    funext (generatorBaseWithWork_value order data columns (prepareBasisEvaluationWithWork_value data)
      zeroDual (zeroDualWithWork_value data.size) s)
  have hmul : (fun x y => (mul x y).value) = multiplyExtension data := funext fun x => funext (hm x)
  have hinv : (fun x => (inv x).value) = invertExtension data := funext hi
  simp only [generatorTableWithWork, Counted.bind_value, Counted.cacheOfFnWithWork_value, pairedAddressWithWork_value]
  change (fun p => pairedAddress (fun x y => (mul x y).value) (fun x => (inv x).value)
    (fun x => (generatorBaseWithWork order columns zeroDual s x).value) k m p) = _
  rw [hbase, hmul, hinv]
  rfl

private theorem generatorTableWithWork_work_le (order : Fin a ≃ A) (labels : Fin d ≃ Labels A k m)
    (data : State (a * 2 ^ (8 * t))) (s : A → Ordinal t)
    (mul : Address data → Address data → Counted (Address data))
    (inv : Address data → Counted (Address data)) (M B : ℕ)
    (hm : ∀ x y, (mul x y).work ≤ M) (hi : ∀ x, (inv x).work ≤ M)
    (hb : ∀ i, (generatorBaseWithWork order (prepareBasisEvaluationWithWork data).value
      (zeroDualWithWork data.size).value s i).work ≤ B) :
    (generatorTableWithWork order labels data s mul inv).work ≤
      (prepareBasisEvaluationWithWork data).work + ((zeroDualWithWork data.size).work +
        (d + 1) * (2 ^ k * (B + M + 8 * (k + 1)) + Counted.tableControlWork d)) := by
  simp only [generatorTableWithWork, Counted.bind_work]
  exact Nat.add_le_add_left (Nat.add_le_add_left (Counted.cacheOfFnWithWork_work_le labels _ _
    (fun p => pairedAddressWithWork_work_le mul inv _ k m p M B hm hi hb)) _) _

private abbrev generatorReadConstant (a : ℕ) : ℕ := basisEvaluationConstant a + 2025
/-- Constant for one generator table at fixed local data. -/
def generatorTableWorkConstant (a d k : ℕ) : ℕ :=
  basisMemoryConstant a + (zeroDualWorkConstant a +
    (d + 1) * (2 ^ k * (generatorReadConstant a + memoryOperationConstant a + 8 * (k + 1)) +
      Counted.tableControlWork d))

/-- At fixed orders and amplification power the full table has polynomial bit work in the seed size. -/
theorem generatorTableWithWork_polynomial (order : Fin a ≃ A) (labels : Fin d ≃ Labels A k m)
    (data : State (a * 2 ^ (8 * t))) (s : A → Ordinal t)
    (tables : Tables data.size t) (hsize : data.size ≤ a * 2 ^ (8 * t)) :
    let mul := evaluateFromBitsWithWork tables multiplyFormula
    let inv := evaluateFromBitsWithWork tables invertFormula
    (generatorTableWithWork order labels data s mul (fun x => inv x x)).work ≤
      generatorTableWorkConstant a d k * (2 ^ (8 * t)) ^ 7 := by
  let h := 2 ^ (8 * t)
  let B := generatorReadConstant a
  let M := memoryOperationConstant a
  let mul := evaluateFromBitsWithWork tables multiplyFormula
  let inv := evaluateFromBitsWithWork tables invertFormula
  have hp : 0 < h := Nat.pow_pos (by decide)
  have hpow (i j : ℕ) (hi : i ≤ j) : h ^ i ≤ h ^ j := Nat.pow_le_pow_right hp hi
  have hConstant (C : ℕ) : C ≤ C * h ^ 7 := Nat.le_mul_of_pos_right _ (Nat.pow_pos hp)
  have hw : 8 * t + 1 ≤ h := Nat.lt_two_pow_self
  let zeroDual := zeroDualWithWork data.size
  have hb (i : Bool × Bool × A) :
      (generatorBaseWithWork order (prepareBasisEvaluationWithWork data).value zeroDual.value s i).work ≤
        B * h ^ 7 := calc
    _ ≤ basisEvaluationConstant a * h ^ 3 + 2021 * (8 * t + 1) ^ 3 + 4 :=
      generatorBaseWithWork_work_le order _ zeroDual.value s _ (basisEvaluationWithWork_work_le data hsize) i
    _ ≤ basisEvaluationConstant a * h ^ 3 + 2021 * h ^ 3 + 4 * h ^ 3 :=
      Nat.add_le_add (Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hw 3)) _)
        (Nat.le_mul_of_pos_right _ (Nat.pow_pos hp))
    _ = B * h ^ 3 := by dsimp only [B, generatorReadConstant]; ring
    _ ≤ B * h ^ 7 := Nat.mul_le_mul_left _ (hpow 3 7 (by decide))
  have hm (x y : Address data) : (mul x y).work ≤ M * h ^ 7 := by
    rw [show (mul x y).work = memoryOperationWork tables x y multiplyFormula from evaluateFromBitsWithWork_work ..]
    exact (memoryOperationWork_polynomial hsize tables x y).1
  have hi (x : Address data) : (inv x x).work ≤ M * h ^ 7 := by
    rw [show (inv x x).work = memoryOperationWork tables x x invertFormula from evaluateFromBitsWithWork_work ..]
    exact (memoryOperationWork_polynomial hsize tables x x).2
  have hMemory : (prepareBasisEvaluationWithWork data).work ≤ basisMemoryConstant a * h ^ 7 :=
    (prepareBasisEvaluationWithWork_work_le data hsize).trans (Nat.mul_le_mul_left _ (hpow 4 7 (by decide)))
  have hZero : zeroDual.work ≤ zeroDualWorkConstant a * h ^ 7 :=
    (zeroDualWithWork_work_le hp hsize).trans (Nat.mul_le_mul_left _ (hpow 3 7 (by decide)))
  calc
    _ ≤ (prepareBasisEvaluationWithWork data).work + (zeroDual.work +
        (d + 1) * (2 ^ k * (B * h ^ 7 + M * h ^ 7 + 8 * (k + 1)) + Counted.tableControlWork d)) :=
      generatorTableWithWork_work_le order labels data s mul (fun x => inv x x) _ _ hm hi hb
    _ ≤ basisMemoryConstant a * h ^ 7 + (zeroDualWorkConstant a * h ^ 7 + (d + 1) *
        (2 ^ k * (B * h ^ 7 + M * h ^ 7 + (8 * (k + 1)) * h ^ 7) + Counted.tableControlWork d * h ^ 7)) :=
      Nat.add_le_add hMemory (Nat.add_le_add hZero (Nat.mul_le_mul_left _ (Nat.add_le_add
        (Nat.mul_le_mul_left _ (Nat.add_le_add_left (hConstant _) _)) (hConstant _))))
    _ = generatorTableWorkConstant a d k * h ^ 7 := by
      dsimp only [B, M, generatorTableWorkConstant]
      ring

end QLDPCEncoding.CongruenceSeed.SLThreeAddress.Ordered
