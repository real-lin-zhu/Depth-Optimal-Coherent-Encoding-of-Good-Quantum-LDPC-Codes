import QLDPCEncoding.BinaryFormula
import QLDPCEncoding.CongruenceEdgeAddresses
import QLDPCEncoding.OrdinalTableWork
import Mathlib.Data.Nat.Bitwise

/-!
# Binary formulas for packed extension arithmetic

Preprocessing stores bits of the seed multiplication and inversion tables
and the matrices for the dual action. Multiplication and inversion can
then be evaluated on packed inputs using only bit reads, XOR and AND.
Every output bit is verified against the existing address arithmetic.
-/

namespace QLDPCEncoding.CongruenceSeed.SLThreeAddress

open BinaryKernelElimination

namespace PackedArithmetic

variable {a k t : ℕ}

def ordinalBits (x : Ordinal t) (i : Fin (8 * t)) : Bit :=
  if x.val.testBit i.val then 1 else 0

theorem ordinalBits_injective : Function.Injective (ordinalBits (t := t)) := by
  intro x y h
  apply Fin.ext
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < 8 * t
  · have he := congrFun h ⟨i, hi⟩
    change (if x.val.testBit i then (1 : Bit) else 0) = (if y.val.testBit i then 1 else 0) at he
    cases hx : x.val.testBit i <;> cases hy : y.val.testBit i <;> simp_all
  · have hb := Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) (Nat.le_of_not_gt hi)
    rw [Nat.testBit_lt_two_pow (x.isLt.trans_le hb), Nat.testBit_lt_two_pow (y.isLt.trans_le hb)]

private def pairBits (p : Ordinal t × Ordinal t) (i : Fin (8 * t + 8 * t)) : Bit :=
  Sum.elim (ordinalBits p.1) (ordinalBits p.2) (finSumFinEquiv.symm i)

private theorem pairBits_injective : Function.Injective (pairBits (t := t)) := by
  intro x y h
  apply Prod.ext
  · apply ordinalBits_injective
    funext i
    have hi := congrFun h (finSumFinEquiv (.inl i : Fin (8 * t) ⊕ Fin (8 * t)))
    simp only [pairBits, Equiv.symm_apply_apply] at hi
    exact hi
  · apply ordinalBits_injective
    funext i
    have hi := congrFun h (finSumFinEquiv (.inr i : Fin (8 * t) ⊕ Fin (8 * t)))
    simp only [pairBits, Equiv.symm_apply_apply] at hi
    exact hi

abbrev AddressBit (k t : ℕ) := Fin k ⊕ Fin (8 * t)

def addressBits (x : ExtensionAddress k t) : AddressBit k t → Bit :=
  Sum.elim (word x.1) (ordinalBits x.2)

theorem addressBits_injective : Function.Injective (addressBits (k := k) (t := t)) := by
  intro x y h
  apply Prod.ext
  · apply Vector.ext
    intro i hi
    exact congrFun h (.inl ⟨i, hi⟩)
  · exact ordinalBits_injective (funext fun j => congrFun h (.inr j))

private def seedOutputBitWithWork (read : AddressBit k t → Counted Bit) (j : Fin (8 * t)) : Counted Bool :=
  let bit := read (.inr j)
  ⟨decide (bit.value = 1), bit.work + 2⟩

/-- Read the output bits once and pack the dual and seed fields in their original order. -/
def addressFromBitsWithWork (read : AddressBit k t → Counted Bit) : Counted (ExtensionAddress k t) :=
  let dual := Counted.vectorOfFnWithWork fun i => read (.inl i)
  let seed := Counted.bitVecOfFnWithWork (seedOutputBitWithWork read)
  ⟨(dual.value, seed.value.toFin), dual.work + seed.work + 4⟩

theorem addressBits_fromBitsWithWork (read : AddressBit k t → Counted Bit) :
    addressBits (addressFromBitsWithWork read).value = fun i => (read i).value := by
  funext i
  cases i with
  | inl j => simp [addressFromBitsWithWork, addressBits, word]
  | inr j =>
    change (if (Counted.bitVecOfFnWithWork (seedOutputBitWithWork read)).value.getLsbD j.val
      then (1 : Bit) else 0) = (read (.inr j)).value
    rw [Counted.bitVecOfFnWithWork_getLsbD]
    have h : ∀ b : Bit, (if decide (b = 1) then (1 : Bit) else 0) = b := by decide
    exact h (read (.inr j)).value

/-- Work for the cursors, writes, and packing, in addition to the work of producing the bits. -/
def addressPackingWork (k t : ℕ) : ℕ :=
  let s := 8 * t
  Counted.vectorControlWork k + ((s + 1) * Counted.tableControlWork s + 20 * (s + 1) ^ 2 + 2 * s) + 4

theorem addressFromBitsWithWork_work_le_sum (read : AddressBit k t → Counted Bit) :
    (addressFromBitsWithWork read).work ≤ (∑ i, (read i).work) + addressPackingWork k t := by
  have hd := Counted.vectorOfFnWithWork_work_le_width_sum (fun i : Fin k => read (.inl i))
  have hs := Counted.bitVecOfFnWithWork_work_le_sum (seedOutputBitWithWork read)
  simp only [seedOutputBitWithWork, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, Nat.nsmul_eq_mul] at hs
  have h := Nat.add_le_add_right (Nat.add_le_add hd hs) 4
  unfold addressFromBitsWithWork addressPackingWork
  rw [Fintype.sum_sum_type]
  dsimp only at h ⊢
  omega

theorem seedWidth_sq_le (t : ℕ) : (8 * t + 1) ^ 2 ≤ 2 ^ (8 * t) := by
  induction t with
  | zero => decide
  | succ t ih =>
    rw [Nat.mul_succ, pow_add]
    calc
      _ ≤ (9 * (8 * t + 1)) ^ 2 := Nat.pow_le_pow_left (by omega) 2
      _ = 81 * (8 * t + 1) ^ 2 := by ring
      _ ≤ 2 ^ 8 * 2 ^ (8 * t) := Nat.mul_le_mul (by decide) ih
      _ = _ := Nat.mul_comm ..

def addressPackingConstant (a : ℕ) : ℕ := 1625 * (a + 1) ^ 3 + 2026

theorem addressPackingWork_quadratic (hsize : k ≤ a * 2 ^ (8 * t)) :
    addressPackingWork k t ≤ addressPackingConstant a * (2 ^ (8 * t)) ^ 2 := by
  let h := 2 ^ (8 * t)
  let s := 8 * t
  have hp : 0 < h := Nat.pow_pos (by decide)
  have hk : k + 1 ≤ (a + 1) * h := by
    rw [Nat.add_mul, Nat.one_mul]
    exact Nat.add_le_add hsize hp
  have hs : s + 1 ≤ h := Nat.lt_two_pow_self
  have hScale : h ≤ h ^ 2 := Nat.le_self_pow (by decide) _
  have h₂ : (s + 1) ^ 2 ≤ h ^ 2 := (seedWidth_sq_le t).trans hScale
  have h₁ : s ≤ h ^ 2 := ((Nat.le_succ _).trans hs).trans hScale
  have h₃ : (s + 1) ^ 3 ≤ h ^ 2 := calc
    _ = (s + 1) ^ 2 * (s + 1) := pow_succ ..
    _ ≤ h * h := Nat.mul_le_mul (seedWidth_sq_le t) hs
    _ = _ := (pow_two h).symm
  have hwidth : ((BinaryWordWork.ordinalWidthWithWork k).value + 1) ^ 2 ≤ (a + 1) ^ 2 * h := calc
    _ ≤ ((a + 1) * (s + 1)) ^ 2 :=
      Nat.pow_le_pow_left (BinaryWordWork.ordinalWidthWithWork_le_scaledPow hsize) 2
    _ = (a + 1) ^ 2 * (s + 1) ^ 2 := Nat.mul_pow ..
    _ ≤ _ := Nat.mul_le_mul_left _ (seedWidth_sq_le t)
  have hDual : Counted.vectorControlWork k ≤ ((a + 1) * h) * (1625 * ((a + 1) ^ 2 * h)) :=
    Nat.mul_le_mul hk (Nat.mul_le_mul_left _ hwidth)
  have hSeed : (s + 1) * Counted.tableControlWork s ≤ 2000 * h ^ 2 := calc
    _ = 2000 * (s + 1) ^ 3 := by unfold Counted.tableControlWork; ring
    _ ≤ _ := Nat.mul_le_mul_left _ h₃
  calc
    _ ≤ ((a + 1) * h) * (1625 * ((a + 1) ^ 2 * h)) + (2000 * h ^ 2 + 20 * h ^ 2 + 2 * h ^ 2) + 4 * h ^ 2 :=
      Nat.add_le_add (Nat.add_le_add hDual (Nat.add_le_add
        (Nat.add_le_add hSeed (Nat.mul_le_mul_left _ h₂)) (Nat.mul_le_mul_left _ h₁)))
        (Nat.le_mul_of_pos_right _ (Nat.pow_pos hp))
    _ = _ := by unfold addressPackingConstant; ring

theorem addressPackingWork_polynomial (hsize : k ≤ a * 2 ^ (8 * t)) :
    addressPackingWork k t ≤ addressPackingConstant a * (2 ^ (8 * t)) ^ 3 :=
  (addressPackingWork_quadratic hsize).trans (Nat.mul_le_mul_left _
    (Nat.pow_le_pow_right (Nat.pow_pos (by decide)) (by decide)))

structure Tables (k t : ℕ) where
  products : Vector (Vector (Word (8 * t)) (2 ^ (8 * t))) (2 ^ (8 * t))
  inverses : Vector (Word (8 * t)) (2 ^ (8 * t))
  actions : Vector (Vector (Word k) k) (2 ^ (8 * t))
  inverseActions : Vector (Vector (Word k) k) (2 ^ (8 * t))

def buildTables (data : State (a * 2 ^ (8 * t))) : Tables data.size t where
  products := Vector.ofFn fun x => Vector.ofFn fun y => Vector.ofFn (ordinalBits (ordinalMultiply x y))
  inverses := Vector.ofFn fun x => Vector.ofFn (ordinalBits (ordinalInvert x))
  actions := Vector.ofFn fun x => Vector.ofFn (shiftRow data x)
  inverseActions := Vector.ofFn fun x => Vector.ofFn (shiftRow data (ordinalInvert x))

/-- Input ports for the two addresses and the preprocessed bit tables. -/
inductive Input (k t : ℕ) where
  | dual (right : Bool) (i : Fin k)
  | seed (right : Bool) (i : Fin (8 * t))
  | product (x y : Ordinal t) (i : Fin (8 * t))
  | inverse (x : Ordinal t) (i : Fin (8 * t))
  | action (inverse : Bool) (x : Ordinal t) (i j : Fin k)

def inputs (tables : Tables k t) (x y : ExtensionAddress k t) : Input k t → Bit
  | .dual right i => word (if right then y.1 else x.1) i
  | .seed right i => ordinalBits (if right then y.2 else x.2) i
  | .product u v i => word tables.products[u.val][v.val] i
  | .inverse u i => word tables.inverses[u.val] i
  | .action inverse u i j =>
    let rows := if inverse then tables.inverseActions else tables.actions
    word rows[u.val][i.val] j

open BinaryFormula (eval work)

private def seedQuery : Fin (8 * t) → BinaryFormula (Input k t) :=
  fun i => .input (.seed false i)

private def seedPairQuery (i : Fin (8 * t + 8 * t)) : BinaryFormula (Input k t) :=
  (finSumFinEquiv.symm i).elim (fun j => .input (.seed false j)) (fun j => .input (.seed true j))

private def actionBit (inverse : Bool) (i j : Fin k) : BinaryFormula (Input k t) :=
  BinaryFormula.lookup ordinalBits seedQuery (fun x => .input (.action inverse x i j))

private def actionFormula (inverse right : Bool) (i : Fin k) : BinaryFormula (Input k t) :=
  BinaryFormula.dot ((List.finRange k).map fun j => (actionBit inverse i j, .input (.dual right j)))

def multiplyFormula : AddressBit k t → BinaryFormula (Input k t)
  | .inl i => .xor (.input (.dual false i)) (actionFormula false true i)
  | .inr j =>
    BinaryFormula.lookup (pairBits ∘ finProdFinEquiv.symm) seedPairQuery fun p =>
      let xy := finProdFinEquiv.symm p
      .input (.product xy.1 xy.2 j)

def invertFormula : AddressBit k t → BinaryFormula (Input k t)
  | .inl i => actionFormula true false i
  | .inr j => BinaryFormula.lookup ordinalBits seedQuery (fun x => .input (.inverse x j))

variable (data : State (a * 2 ^ (8 * t))) (x y : ExtensionAddress data.size t)

private theorem eval_actionBit (inverse : Bool) (i j : Fin data.size) :
    eval (inputs (buildTables data) x y) (actionBit inverse i j) =
      word (shiftRow data (if inverse then ordinalInvert x.2 else x.2) i) j := by
  unfold actionBit
  rw [BinaryFormula.eval_lookup _ _ ordinalBits_injective _ _ x.2 (fun _ => rfl)]
  cases inverse <;> simp [eval, inputs, buildTables]

private theorem eval_actionFormula (inverse right : Bool) (i : Fin data.size) :
    eval (inputs (buildTables data) x y) (actionFormula inverse right i) =
      pairing (shiftRow data (if inverse then ordinalInvert x.2 else x.2) i)
        (if right then y.1 else x.1) := by
  rw [actionFormula, BinaryFormula.eval_dot, List.map_map, pairing]
  apply congrArg List.sum
  apply List.map_congr_left
  intro j _
  rw [Function.comp_apply, eval_actionBit]
  rfl

theorem eval_multiplyFormula (i : AddressBit data.size t) :
    eval (inputs (buildTables data) x y) (multiplyFormula i) = addressBits (multiplyExtension data x y) i := by
  cases i with
  | inl j =>
    simp [multiplyFormula, eval, inputs, eval_actionFormula, addressBits, multiplyExtension_dualBit]
  | inr j =>
    have hquery (i : Fin (8 * t + 8 * t)) :
        eval (inputs (buildTables data) x y) (seedPairQuery i) =
          (pairBits ∘ finProdFinEquiv.symm) (finProdFinEquiv (x.2, y.2)) i := by
      simp only [Function.comp_apply, Equiv.symm_apply_apply, seedPairQuery, pairBits]
      cases finSumFinEquiv.symm i <;> rfl
    unfold multiplyFormula
    rw [BinaryFormula.eval_lookup _ _ (pairBits_injective.comp finProdFinEquiv.symm.injective)
      _ _ (finProdFinEquiv (x.2, y.2)) hquery]
    simp [eval, inputs, buildTables, word, addressBits, multiplyExtension]

theorem eval_invertFormula (i : AddressBit data.size t) :
    eval (inputs (buildTables data) x x) (invertFormula i) = addressBits (invertExtension data x) i := by
  cases i with
  | inl j =>
    simp [invertFormula, eval_actionFormula, addressBits, invertExtension_dualBit]
  | inr j =>
    unfold invertFormula
    rw [BinaryFormula.eval_lookup _ _ ordinalBits_injective _ _ x.2 (fun _ => rfl)]
    simp [eval, inputs, buildTables, word, addressBits, invertExtension]

private theorem work_actionBit_le (inverse : Bool) (i j : Fin k) :
    work (actionBit (t := t) inverse i j) ≤ 1 + 2 ^ (8 * t) * (6 * (8 * t) + 4) := by
  unfold actionBit
  refine (BinaryFormula.work_lookup_le ordinalBits seedQuery _ 1 1 (fun _ => le_rfl)
    (fun _ => le_rfl)).trans_eq ?_
  ring

private theorem work_actionFormula_le (inverse right : Bool) (i : Fin k) :
    work (actionFormula (t := t) inverse right i) ≤
      1 + k * (4 + 2 ^ (8 * t) * (6 * (8 * t) + 4)) := by
  unfold actionFormula
  have h : ∀ p ∈ (List.finRange k).map
      (fun j => (actionBit (t := t) inverse i j, BinaryFormula.input (Input.dual (t := t) right j))),
      work p.1 + work p.2 ≤ (1 + 2 ^ (8 * t) * (6 * (8 * t) + 4)) + 1 := by
    intro pi hpi
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp hpi
    exact Nat.add_le_add_right (work_actionBit_le inverse i j) 1
  refine (BinaryFormula.work_dot_le _ _ h).trans_eq ?_
  rw [List.length_map, List.length_finRange]
  ring

/-- A common bound for any output bit of multiplication or inversion. -/
def operationWorkBound (k t : ℕ) : ℕ :=
  let h := 2 ^ (8 * t)
  let w := 8 * t
  (3 + k * (4 + h * (6 * w + 4))) + (1 + (h * h) * (12 * w + 4))

theorem work_multiplyFormula_le (i : AddressBit k t) :
    work (multiplyFormula i) ≤ operationWorkBound k t := by
  cases i with
  | inl j =>
    simp only [multiplyFormula, work]
    exact (Nat.add_le_add_right (Nat.add_le_add_left (work_actionFormula_le false true j) 1) 1).trans
      (by dsimp only [operationWorkBound]; omega)
  | inr j =>
    have hquery (i : Fin (8 * t + 8 * t)) : work (seedPairQuery (k := k) i) ≤ 1 := by
      unfold seedPairQuery
      cases finSumFinEquiv.symm i <;> rfl
    have hvalue (p : Fin (2 ^ (8 * t) * 2 ^ (8 * t))) :
        work (.input (Input.product (k := k)
          (finProdFinEquiv.symm p).1 (finProdFinEquiv.symm p).2 j)) ≤ 1 := le_rfl
    have h := BinaryFormula.work_lookup_le
      (pairBits ∘ finProdFinEquiv.symm) seedPairQuery _ 1 1 hquery hvalue
    change work (multiplyFormula (.inr j : AddressBit k t)) ≤ _
    refine h.trans ?_
    calc
      _ = 1 + (2 ^ (8 * t) * 2 ^ (8 * t)) * (12 * (8 * t) + 4) := by ring
      _ ≤ operationWorkBound k t := Nat.le_add_left _ _

theorem work_invertFormula_le (i : AddressBit k t) :
    work (invertFormula i) ≤ operationWorkBound k t := by
  cases i with
  | inl j =>
    exact (work_actionFormula_le true false j).trans (by dsimp only [operationWorkBound]; omega)
  | inr j =>
    let h := 2 ^ (8 * t)
    let w := 8 * t
    have hp : 0 < h := Nat.pow_pos (by decide)
    have hwork := BinaryFormula.work_lookup_le ordinalBits (seedQuery (k := k)) (fun x => .input (.inverse x j))
      1 1 (fun _ => le_rfl) (fun _ => le_rfl)
    refine hwork.trans ?_
    calc
      _ = 1 + h * (6 * w + 4) := by dsimp only [h, w]; ring
      _ ≤ 1 + (h * h) * (12 * w + 4) := Nat.add_le_add_left
        (Nat.mul_le_mul (Nat.le_mul_of_pos_right h hp) (by omega)) 1
      _ ≤ operationWorkBound k t := Nat.le_add_left _ _

/-- Work to evaluate and write all of the output bits. -/
def outputWork (operation : AddressBit k t → BinaryFormula (Input k t)) : ℕ :=
  ∑ i, (work (operation i) + 1)

theorem outputWork_le (operation : AddressBit k t → BinaryFormula (Input k t))
    (hwork : ∀ i, work (operation i) ≤ operationWorkBound k t) :
    outputWork operation ≤ (k + 8 * t) * (operationWorkBound k t + 1) := by
  unfold outputWork
  calc
    _ ≤ ∑ _i : AddressBit k t, (operationWorkBound k t + 1) :=
      Finset.sum_le_sum fun i _ => Nat.add_le_add_right (hwork i) 1
    _ = _ := by simp [Fintype.card_sum]

private theorem operationWorkBound_width (hsize : k ≤ a * 2 ^ (8 * t)) :
    operationWorkBound k t ≤ (20 + 14 * a) * (2 ^ (8 * t)) ^ 2 * (8 * t + 1) := by
  let h := 2 ^ (8 * t)
  let s := 8 * t
  let w := s + 1
  have hp : 0 < h := Nat.pow_pos (by decide)
  have hw : 0 < w := Nat.succ_pos _
  have h₁ : 6 * s + 4 ≤ 10 * w := by dsimp only [w]; omega
  have h₂ : 12 * s + 4 ≤ 16 * w := by dsimp only [w]; omega
  have h₃ : 4 + h * (6 * s + 4) ≤ 14 * (h * w) := calc
    _ ≤ 4 * (h * w) + h * (10 * w) :=
      Nat.add_le_add (Nat.le_mul_of_pos_right _ (Nat.mul_pos hp hw)) (Nat.mul_le_mul_left _ h₁)
    _ = _ := by ring
  let B := h ^ 2 * w
  have hB : 0 < B := Nat.mul_pos (Nat.pow_pos hp) hw
  change (3 + k * (4 + h * (6 * s + 4))) + (1 + (h * h) * (12 * s + 4)) ≤ (20 + 14 * a) * h ^ 2 * w
  calc
    _ ≤ (3 * B + (a * h) * (14 * (h * w))) + (1 * B + (h * h) * (16 * w)) :=
      Nat.add_le_add (Nat.add_le_add (Nat.le_mul_of_pos_right _ hB) (Nat.mul_le_mul hsize h₃))
        (Nat.add_le_add (Nat.le_mul_of_pos_right _ hB) (Nat.mul_le_mul_left _ h₂))
    _ = _ := by dsimp only [B]; ring

/-- The formula-node count retains the explicit seed bit width. -/
theorem addressOperationWork_width (hsize : k ≤ a * 2 ^ (8 * t)) :
    let h := 2 ^ (8 * t)
    let w := 8 * t + 1
    outputWork (multiplyFormula (k := k) (t := t)) ≤ (a + 1) * (21 + 14 * a) * (h ^ 3 * w) ∧
    outputWork (invertFormula (k := k) (t := t)) ≤ (a + 1) * (21 + 14 * a) * (h ^ 3 * w) := by
  let h := 2 ^ (8 * t)
  let w := 8 * t + 1
  have hp : 0 < h := Nat.pow_pos (by decide)
  have hwidth : k + 8 * t ≤ (a + 1) * h := by
    rw [Nat.add_mul, one_mul]
    exact Nat.add_le_add hsize Nat.lt_two_pow_self.le
  have hbit : operationWorkBound k t + 1 ≤ (21 + 14 * a) * (h ^ 2 * w) := calc
    _ ≤ (20 + 14 * a) * h ^ 2 * w + 1 * (h ^ 2 * w) :=
      Nat.add_le_add (operationWorkBound_width hsize)
        (Nat.le_mul_of_pos_right _ (Nat.mul_pos (Nat.pow_pos hp) (Nat.succ_pos _)))
    _ = _ := by ring
  have hbound : (k + 8 * t) * (operationWorkBound k t + 1) ≤ (a + 1) * (21 + 14 * a) * (h ^ 3 * w) :=
    (Nat.mul_le_mul hwidth hbit).trans_eq (by ring)
  exact ⟨(outputWork_le _ work_multiplyFormula_le).trans hbound,
    (outputWork_le _ work_invertFormula_le).trans hbound⟩

/-- With (h=2^{8t}) seed addresses and at most a*h dual bits, the
number of formula nodes is polynomial in h. -/
theorem addressOperationWork_polynomial (hsize : k ≤ a * 2 ^ (8 * t)) :
    let h := 2 ^ (8 * t)
    outputWork (multiplyFormula (k := k) (t := t)) ≤ (a + 1) * (21 + 14 * a) * h ^ 4 ∧
    outputWork (invertFormula (k := k) (t := t)) ≤ (a + 1) * (21 + 14 * a) * h ^ 4 := by
  let h := 2 ^ (8 * t)
  let C := (a + 1) * (21 + 14 * a)
  have hscale : C * (h ^ 3 * (8 * t + 1)) ≤ C * h ^ 4 :=
    (Nat.mul_le_mul_left C (Nat.mul_le_mul_left (h ^ 3) Nat.lt_two_pow_self)).trans_eq
      (by change C * (h ^ 3 * h) = C * h ^ 4; ring)
  obtain ⟨hm, hi⟩ := addressOperationWork_width hsize
  exact ⟨hm.trans hscale, hi.trans hscale⟩

end PackedArithmetic

end QLDPCEncoding.CongruenceSeed.SLThreeAddress
