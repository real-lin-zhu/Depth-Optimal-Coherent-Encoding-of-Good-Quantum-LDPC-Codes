import QLDPCEncoding.CongruenceSeedBitWork
import QLDPCEncoding.CongruenceSeedLabelAddresses
import QLDPCEncoding.OrdinalTableWork

/-!
# Binary addresses for the seed generators

Each free matrix entry of a signed transvection or paired diagonal sign
has digit zero, one, or minus one. Write the bits of those digits
directly, then evaluate the fixed tree for each amplified label.
-/

namespace QLDPCEncoding.CongruenceSeed.SLThreeAddress

section Amplification

variable {I X : Type}

def powerAddressWithWork (mul : X → X → Counted X) (base : I → Counted X) :
    (k : ℕ) → WalkPowerLabel I k → Counted X
  | 0, p =>
    let entry := base p
    ⟨entry.value, entry.work + 4⟩
  | k + 1, p => do
    let left ← powerAddressWithWork mul base k p.1
    let right ← powerAddressWithWork mul base k p.2
    let entry := mul left right
    ⟨entry.value, entry.work + 4 * (k + 2)⟩

theorem powerAddressWithWork_value (mul : X → X → Counted X) (base : I → Counted X) :
    ∀ k p, (powerAddressWithWork mul base k p).value =
      powerAddress (fun x y => (mul x y).value) (fun x => (base x).value) k p
  | 0, _ => rfl
  | k + 1, p => by
    simp only [powerAddressWithWork, Counted.bind_value, powerAddress, powerAddressWithWork_value]

private theorem powerAddressWithWork_work_le (mul : X → X → Counted X) (base : I → Counted X)
    (M B T : ℕ) (hm : ∀ x y, (mul x y).work ≤ M) (hb : ∀ x, (base x).work ≤ B) :
    ∀ k p, 4 * (k + 1) ≤ T →
      (powerAddressWithWork mul base k p).work + M + T ≤ 2 ^ k * (B + M + 2 * T)
  | 0, p, hT => by
    have hp := hb p
    simp only [powerAddressWithWork, pow_zero, one_mul]
    omega
  | k + 1, p, hT => by
    have hPred : 4 * (k + 1) ≤ T := by omega
    have hL := powerAddressWithWork_work_le mul base M B T hm hb k p.1 hPred
    have hR := powerAddressWithWork_work_le mul base M B T hm hb k p.2 hPred
    have hmul := hm (powerAddressWithWork mul base k p.1).value
      (powerAddressWithWork mul base k p.2).value
    simp only [powerAddressWithWork, Counted.bind_work]
    rw [pow_succ', Nat.mul_assoc, two_mul]
    omega

def pairedAddressWithWork (mul : X → X → Counted X) (inv : X → Counted X) (base : I → Counted X)
    (k m : ℕ) (p : Bool × (Fin (m + 1) × WalkPowerLabel I k)) : Counted X := do
  let x ← powerAddressWithWork mul base k p.2.2
  let entry := if p.1 then inv x else pure x
  ⟨entry.value, entry.work + 4⟩

theorem pairedAddressWithWork_value (mul : X → X → Counted X) (inv : X → Counted X)
    (base : I → Counted X) (k m : ℕ) (p : Bool × (Fin (m + 1) × WalkPowerLabel I k)) :
    (pairedAddressWithWork mul inv base k m p).value =
      pairedAddress (fun x y => (mul x y).value) (fun x => (inv x).value) (fun x => (base x).value) k m p := by
  rcases p with ⟨b, i, w⟩
  cases b <;> simp [pairedAddressWithWork, pairedAddress, powerAddressWithWork_value]

theorem pairedAddressWithWork_work_le (mul : X → X → Counted X) (inv : X → Counted X)
    (base : I → Counted X) (k m : ℕ) (p : Bool × (Fin (m + 1) × WalkPowerLabel I k))
    (M B : ℕ) (hm : ∀ x y, (mul x y).work ≤ M) (hi : ∀ x, (inv x).work ≤ M)
    (hb : ∀ x, (base x).work ≤ B) :
    (pairedAddressWithWork mul inv base k m p).work ≤ 2 ^ k * (B + M + 8 * (k + 1)) := by
  let x := powerAddressWithWork mul base k p.2.2
  have h : (if p.1 then inv x.value else pure x.value).work ≤ M := by
    split
    · exact hi _
    · exact Nat.zero_le _
  change x.work + ((if p.1 then inv x.value else pure x.value).work + 4) ≤ _
  calc
    _ ≤ x.work + M + 4 * (k + 1) := by omega
    _ ≤ 2 ^ k * (B + M + 2 * (4 * (k + 1))) :=
      powerAddressWithWork_work_le mul base M B _ hm hb k p.2.2 (Nat.le_refl _)
    _ = _ := by ring

end Amplification

variable {t : ℕ}

private inductive SeedDigit
  | zero | one | negOne

private def SeedDigit.residue (t : ℕ) : SeedDigit → ZMod (2 ^ t)
  | .zero => 0
  | .one => 1
  | .negOne => -1

private def SeedDigit.bit : SeedDigit → ℕ → Bool
  | .zero, _ => false
  | .one, j => decide (j = 0)
  | .negOne, _ => true

private theorem negOne_residue_val (t : ℕ) : (-1 : ZMod (2 ^ t)).val = 2 ^ t - 1 := by
  have hp : 0 < 2 ^ t := pow_pos (by decide) _
  have hcast : (((2 ^ t - 1 : ℕ)) : ZMod (2 ^ t)) = -1 := by
    apply eq_neg_of_add_eq_zero_left
    calc
      _ = (((2 ^ t - 1 + 1 : ℕ)) : ZMod (2 ^ t)) := by rw [Nat.cast_add, Nat.cast_one]
      _ = 0 := by rw [Nat.sub_add_cancel hp, ZMod.natCast_self]
  rw [← hcast, ZMod.val_natCast_of_lt (Nat.sub_lt hp (by decide))]

private theorem SeedDigit.bit_eq (d : SeedDigit) (j : Fin t) :
    d.bit j.val = (d.residue t).val.testBit j.val := by
  cases d with
  | zero => simp [SeedDigit.bit, SeedDigit.residue]
  | one =>
    have hval : (1 : ZMod (2 ^ t)).val = 1 % 2 ^ t := by
      simpa only [Nat.cast_one] using ZMod.val_natCast (2 ^ t) 1
    simp only [SeedDigit.bit, SeedDigit.residue, hval, Nat.testBit_mod_two_pow,
      j.isLt, decide_true, Bool.true_and]
    apply Bool.eq_iff_iff.mpr
    rw [decide_eq_true_eq, Nat.testBit_one_eq_true_iff_self_eq_zero]
  | negOne =>
    simp [SeedDigit.bit, SeedDigit.residue, negOne_residue_val, Nat.testBit_two_pow_sub_one, j.isLt]

private def seedRow (i : Fin 8) : Fin 3 := ⟨i.val / 3, by omega⟩
private def seedColumn (i : Fin 8) : Fin 3 := ⟨i.val % 3, by omega⟩

private def generatorDigit (l : SLThreeLazyLabel) (i : Fin 8) : SeedDigit :=
  let r := seedRow i
  let c := seedColumn i
  if l.1 then
    match l.2 with
    | .inl (pos, p) =>
      if r = p.val.1 ∧ c = p.val.2 then (if pos then .one else .negOne) else .zero
    | .inr p =>
      if r = c ∧ (r = p.val.1 ∨ r = p.val.2) then .negOne else .zero
  else .zero

private theorem evenDigit_ofGroup (g : Group (Fin 3) t) (i : Fin 8) :
    (evenDigitEquiv t (ofGroup g i)).val =
      g.val.val (seedRow i) (seedColumn i) - (1 : Mat t) (seedRow i) (seedColumn i) := by
  let r := seedRow i
  let c := seedColumn i
  let entry := g.val.val r c - (1 : Mat t) r c
  have h : reduce t entry = 0 := by
    have hg := congrFun (congrFun ((mem_seed_iff g.val).mp g.property) r) c
    change reduce t (g.val.val r c) = _ at hg
    have h₁ : reduce t ((1 : Mat t) r c) = (1 : Matrix (Fin 3) (Fin 3) (ZMod 2)) r c := by
      by_cases he : r = c <;> simp [Matrix.one_apply, he]
    change reduce t (g.val.val r c - (1 : Mat t) r c) = 0
    rw [map_sub, hg, h₁, sub_self]
  change (evenDigitEquiv t ((evenDigitEquiv t).symm ⟨entry, h⟩)).val = entry
  exact congrArg Subtype.val ((evenDigitEquiv t).apply_symm_apply ⟨entry, h⟩)

private theorem evenScalar_digit (d : SeedDigit) :
    evenScalar t (d.residue t) = ((2 * (d.residue t).val : ℕ) : Coeff t) := by
  calc
    _ = evenScalar t ((d.residue t).val : ZMod (2 ^ t)) :=
      congrArg (evenScalar t) (ZMod.natCast_zmod_val _).symm
    _ = _ := by rw [← Int.cast_natCast, evenScalar_intCast, Int.cast_natCast, Nat.cast_mul, Nat.cast_two]

@[simp] private theorem evenScalar_one : evenScalar t 1 = 2 := by
  simpa only [Int.cast_one, mul_one] using evenScalar_intCast t 1

@[simp] private theorem evenScalar_neg_one : evenScalar t (-1) = -2 := by
  simpa only [Int.cast_neg, Int.cast_one, mul_neg, mul_one] using evenScalar_intCast t (-1)

private theorem generatorDigit_eq (l : SLThreeLazyLabel) (i : Fin 8) :
    evenScalar t ((generatorDigit l i).residue t) =
      (slThreeLazyGenerator t l).val.val (seedRow i) (seedColumn i) -
        (1 : Mat t) (seedRow i) (seedColumn i) := by
  let r := seedRow i
  let c := seedColumn i
  rcases l with ⟨active, generator⟩
  cases active with
  | false =>
    simp [generatorDigit, slThreeLazyGenerator, lazyCayleyGenerator, SeedDigit.residue]
  | true =>
    rcases generator with ⟨pos, p⟩ | p
    · simp only [slThreeLazyGenerator, lazyCayleyGenerator, if_true, slThreeGenerator]
      rw [evenIntegerTransvection_matrix, Matrix.add_apply, add_sub_cancel_left]
      by_cases hp : r = p.val.1 ∧ c = p.val.2
      · cases pos <;> simp [generatorDigit, r, c, hp, SeedDigit.residue]
      · have hp' : ¬ (p.val.1 = r ∧ p.val.2 = c) := fun h => hp ⟨h.1.symm, h.2.symm⟩
        cases pos <;> simp [generatorDigit, r, c, hp, hp', SeedDigit.residue]
    · have hinv : (-1 : Coeff t)⁻¹ = -1 := ZMod.inv_eq_of_mul_eq_one _ _ _ (by simp)
      change evenScalar t ((generatorDigit (true, .inr p) i).residue t) =
        Matrix.diagonal (fun j => if j = p.val.1 then (-1 : Coeff t)
          else if j = p.val.2 then (-1 : Coeff t)⁻¹ else 1) r c - (1 : Mat t) r c
      rw [show generatorDigit (true, .inr p) i =
        if r = c ∧ (r = p.val.1 ∨ r = p.val.2) then SeedDigit.negOne else .zero from rfl,
        Matrix.diagonal_apply, Matrix.one_apply, hinv]
      by_cases hrc : r = c
      · simp only [hrc, true_and]
        by_cases h₁ : c = p.val.1 <;> by_cases h₂ : c = p.val.2 <;>
          simp [h₁, h₂, SeedDigit.residue] <;> ring
      · simp [hrc, SeedDigit.residue]

private theorem ordinalDigits_seedGeneratorAddress (l : SLThreeLazyLabel) (i : Fin 8) :
    (ordinalDigits t (seedGeneratorAddress t l) i).val = ((generatorDigit l i).residue t).val := by
  let g := slThreeLazyGenerator t l
  let d : Fin (2 ^ t) := ⟨((generatorDigit l i).residue t).val, ZMod.val_lt _⟩
  have hv : ofGroup g i = d := by
    apply (evenDigitEquiv t).injective
    apply Subtype.ext
    rw [evenDigit_ofGroup, ← generatorDigit_eq l]
    exact evenScalar_digit _
  change (ordinalDigits t ((ordinalDigits t).symm (ofGroup g)) i).val = d.val
  rw [Equiv.apply_symm_apply, hv]

private def generatorAddressBit (l : SLThreeLazyLabel) (b : Fin (8 * t)) : Bool :=
  let p : Fin 8 × Fin t := finProdFinEquiv.symm b
  (generatorDigit l p.1).bit p.2.val

private theorem generatorAddressBit_eq (l : SLThreeLazyLabel) (b : Fin (8 * t)) :
    generatorAddressBit l b = (seedGeneratorAddress t l).val.testBit b.val := by
  let x := seedGeneratorAddress t l
  let p : Fin 8 × Fin t := finProdFinEquiv.symm b
  have hp : p.2.val + t * p.1.val = b.val := congrArg Fin.val (finProdFinEquiv.apply_symm_apply b)
  change (generatorDigit l p.1).bit p.2.val = x.val.testBit b.val
  rw [SeedDigit.bit_eq, ← ordinalDigits_seedGeneratorAddress l p.1, ordinalDigit_testBit,
    Nat.add_comm, hp]

private def generatorAddressBitWithWork (l : SLThreeLazyLabel) (b : Fin (8 * t)) : Counted Bool :=
  let p := BinaryWordWork.splitMeasuredWithWork (m := 8) (n := t) b
  ⟨(generatorDigit l p.value.1).bit p.value.2.val, p.work + 8 * (8 * t + 1) + 64⟩

private theorem generatorAddressBitWithWork_value (l : SLThreeLazyLabel) (b : Fin (8 * t)) :
    (generatorAddressBitWithWork l b).value = generatorAddressBit l b := by
  simp only [generatorAddressBitWithWork, generatorAddressBit, BinaryWordWork.splitMeasuredWithWork_value]

private theorem generatorAddressBitWithWork_work_le (l : SLThreeLazyLabel) (b : Fin (8 * t)) :
    (generatorAddressBitWithWork l b).work ≤ 140 * (8 * t + 1) ^ 2 := by
  have h := BinaryWordWork.splitMeasuredWithWork_work_le (m := 8) (n := t) b
  change (BinaryWordWork.splitMeasuredWithWork b).work + 8 * (8 * t + 1) + 64 ≤ _
  exact (Nat.add_le_add_right (Nat.add_le_add_right h _) _).trans (by nlinarith)

/-- Write the literal seed address with a measured bit cursor and digit split. -/
def seedGeneratorAddressWithWork (t : ℕ) (l : SLThreeLazyLabel) : Counted (Ordinal t) :=
  BitVec.toFin <$> Counted.bitVecOfFnWithWork (generatorAddressBitWithWork (t := t) l)

theorem seedGeneratorAddressWithWork_value (t : ℕ) (l : SLThreeLazyLabel) :
    (seedGeneratorAddressWithWork t l).value = seedGeneratorAddress t l := by
  have h : (Counted.bitVecOfFnWithWork (generatorAddressBitWithWork (t := t) l)).value =
      BitVec.ofFin (seedGeneratorAddress t l) := by
    apply BitVec.eq_of_getLsbD_eq_iff.mpr
    intro i hi
    rw [Counted.bitVecOfFnWithWork_getLsbD _ ⟨i, hi⟩, generatorAddressBitWithWork_value]
    exact generatorAddressBit_eq l ⟨i, hi⟩
  simp only [seedGeneratorAddressWithWork, Counted.map_value, h, BitVec.toFin_ofFin]

theorem seedGeneratorAddressWithWork_work_le (t : ℕ) (l : SLThreeLazyLabel) :
    (seedGeneratorAddressWithWork t l).work ≤ 2160 * (8 * t + 1) ^ 3 :=
  Counted.bitVecOfFnWithWork_work_le _ 140 (generatorAddressBitWithWork_work_le l)

theorem ordinalEquiv_symm_one (t : ℕ) : (ordinalEquiv t).symm 1 = (0 : Ordinal t) := by
  let l : SLThreeLazyLabel := (false, .inr ⟨(0, 1), by decide⟩)
  change seedGeneratorAddress t l = 0
  apply Fin.ext
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < 8 * t
  · rw [← generatorAddressBit_eq l ⟨i, hi⟩]
    simp [generatorAddressBit, generatorDigit, SeedDigit.bit, l]
  · have hsize := Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_of_not_gt hi)
    exact (Nat.testBit_lt_two_pow ((seedGeneratorAddress t l).isLt.trans_le hsize)).trans
      (Nat.testBit_lt_two_pow ((0 : Ordinal t).isLt.trans_le hsize)).symm

def amplifiedSeedAddressWithWork (t k : ℕ) (p : AmplifiedSeedLabel SLThreeLazyLabel k) :
    Counted (Ordinal t) :=
  pairedAddressWithWork ordinalMultiplyWithWork ordinalInvertWithWork
    (seedGeneratorAddressWithWork t) k 95 p

theorem amplifiedSeedAddressWithWork_value (t k : ℕ) (p : AmplifiedSeedLabel SLThreeLazyLabel k) :
    (amplifiedSeedAddressWithWork t k p).value = amplifiedSeedAddress t k p := by
  simp only [amplifiedSeedAddressWithWork, amplifiedSeedAddress, pairedAddressWithWork_value,
    ordinalMultiplyWithWork_value, ordinalInvertWithWork_value, seedGeneratorAddressWithWork_value]

def amplifiedSeedWorkConstant (k : ℕ) : ℕ := 2 ^ k * (2160 + 6750 + 8 * (k + 1))

theorem amplifiedSeedAddressWithWork_polynomial (t k : ℕ) (p : AmplifiedSeedLabel SLThreeLazyLabel k) :
    (amplifiedSeedAddressWithWork t k p).work ≤ amplifiedSeedWorkConstant k * (2 ^ (8 * t)) ^ 3 := by
  let h := 2 ^ (8 * t)
  have hp : 0 < h := Nat.pow_pos (by decide)
  have hw : 8 * t + 1 ≤ h := Nat.lt_two_pow_self
  have hc : 8 * (k + 1) ≤ (8 * (k + 1)) * h ^ 3 := Nat.le_mul_of_pos_right _ (Nat.pow_pos hp)
  calc
    _ ≤ 2 ^ k * (2160 * (8 * t + 1) ^ 3 + seedOperationWorkBound t + 8 * (k + 1)) :=
      pairedAddressWithWork_work_le _ _ _ _ _ _ _ _ ordinalMultiplyWithWork_work_le
        ordinalInvertWithWork_work_le (seedGeneratorAddressWithWork_work_le t)
    _ ≤ 2 ^ k * (2160 * h ^ 3 + 6750 * h ^ 3 + (8 * (k + 1)) * h ^ 3) :=
      Nat.mul_le_mul_left _ (Nat.add_le_add
        (Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hw 3)) (seedOperationWorkBound_polynomial t)) hc)
    _ = _ := by unfold amplifiedSeedWorkConstant; ring

end QLDPCEncoding.CongruenceSeed.SLThreeAddress
