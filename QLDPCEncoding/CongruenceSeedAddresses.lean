import QLDPCEncoding.CongruenceSeed
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Nat.Size
import Mathlib.Tactic.Ring

/-!
# Ordered addresses for the three-dimensional congruence seed

The address consists of the eight free entries of a matrix, in row-major
order, after subtracting the identity and dividing by two. The last
diagonal entry is recovered by a determinant correction. Its odd cofactor
is inverted by a finite geometric sum in the residue ring.
-/

namespace QLDPCEncoding.CongruenceSeed.SLThreeAddress

abbrev Digits (t : ℕ) := Fin 8 → Fin (2 ^ t)
abbrev Mat (t : ℕ) := Matrix (Fin 3) (Fin 3) (Coeff t)
abbrev Ordinal (t : ℕ) := Fin (2 ^ (8 * t))

variable {t : ℕ}

/-- The Horner recurrence for the finite geometric sum. -/
def geometric {R : Type*} [Add R] [Mul R] [Zero R] [One R] (z : R) : ℕ → R
  | 0 => 0
  | j + 1 => 1 + z * geometric z j

private theorem mul_geometric (a : Coeff t) (j : ℕ) :
    a * geometric (1 - a) j = 1 - (1 - a) ^ j := by
  induction j with
  | zero => simp [geometric]
  | succ j ih =>
    calc
      _ = a + (1 - a) * (a * geometric (1 - a) j) := by
        rw [geometric]
        ring
      _ = _ := by
        rw [ih, pow_succ (1 - a) j]
        ring

/-- Invert an odd residue by a Horner loop with one recurrence per level. -/
def oddInverse (a : Coeff t) : Coeff t :=
  geometric (1 - a) (t + 1)

theorem mul_oddInverse (a : Coeff t) (ha : reduce t a = 1) :
    a * oddInverse a = 1 := by
  have hEven : reduce t (1 - a) = 0 := by simp [ha]
  let d := (evenDigitEquiv t).symm ⟨1 - a, hEven⟩
  have hd : (2 : Coeff t) * (d.val : Coeff t) = 1 - a := by
    have h : ((2 * d.val : ℕ) : Coeff t) = 1 - a :=
      congrArg Subtype.val ((evenDigitEquiv t).apply_symm_apply ⟨1 - a, hEven⟩)
    rw [Nat.cast_mul, Nat.cast_ofNat] at h
    exact h
  rw [oddInverse, mul_geometric, ← hd, mul_pow]
  have hzero : (2 : Coeff t) ^ (t + 1) = 0 := by
    calc
      _ = ((2 ^ (t + 1) : ℕ) : Coeff t) := by rw [Nat.cast_pow, Nat.cast_ofNat]
      _ = 0 := ZMod.natCast_self _
  rw [hzero, zero_mul, sub_zero]

/-- The leading two-by-two cofactor. -/
def cofactor {R : Type*} [Mul R] [Sub R] (M : Matrix (Fin 3) (Fin 3) R) : R :=
  M 0 0 * M 1 1 - M 0 1 * M 1 0

/-- The fixed-size determinant formula used in the encoder. -/
def determinant {R : Type*} [Add R] [Mul R] [Sub R] (M : Matrix (Fin 3) (Fin 3) R) : R :=
  cofactor M * M 2 2 - M 0 0 * M 1 2 * M 2 1 + M 0 1 * M 1 2 * M 2 0 +
    M 0 2 * M 1 0 * M 2 1 - M 0 2 * M 1 1 * M 2 0

theorem determinant_eq_det (M : Mat t) : determinant M = M.det := by
  rw [Matrix.det_fin_three, determinant, cofactor]
  ring

private def replaceLast (M : Mat t) (z : Coeff t) : Mat t :=
  fun i j => if i = 2 ∧ j = 2 then z else M i j

private theorem determinant_replaceLast (M : Mat t) (z : Coeff t) :
    determinant (replaceLast M z) = determinant M + cofactor M * (z - M 2 2) := by
  have h02 : (0 : Fin 3) ≠ 2 := by decide
  have h12 : (1 : Fin 3) ≠ 2 := by decide
  simp [determinant, cofactor, replaceLast, h02, h12]
  ring

/-- Insert the eight encoded entries before completing the determinant. -/
def freeMatrix (d : Digits t) : Mat t :=
  fun i j => (1 : Mat t) i j +
    if h : 3 * i.val + j.val < 8 then (evenDigitEquiv t (d ⟨3 * i.val + j.val, h⟩)).val
    else 0

private theorem reduce_identity_entry (i j : Fin 3) :
    reduce t ((1 : Mat t) i j) = (1 : Matrix (Fin 3) (Fin 3) (ZMod 2)) i j := by
  by_cases h : i = j <;> simp [Matrix.one_apply, h]

private theorem reduce_freeMatrix (d : Digits t) :
    (reduce t).mapMatrix (freeMatrix d) = 1 := by
  ext i j
  change reduce t ((1 : Mat t) i j +
    if h : 3 * i.val + j.val < 8 then (evenDigitEquiv t (d ⟨3 * i.val + j.val, h⟩)).val
    else 0) = _
  rw [map_add, reduce_identity_entry]
  split
  · rw [(evenDigitEquiv t (d _)).property, add_zero]
  · rw [map_zero, add_zero]

private theorem reduce_cofactor (M : Mat t) (hM : (reduce t).mapMatrix M = 1) :
    reduce t (cofactor M) = 1 := by
  have h i j : reduce t (M i j) = (1 : Matrix (Fin 3) (Fin 3) (ZMod 2)) i j :=
    congrFun (congrFun hM i) j
  have hne : (0 : Fin 3) ≠ 1 := by decide
  simp [cofactor, h, hne, Ne.symm hne]

private def complete (M : Mat t) : Mat t :=
  replaceLast M (M 2 2 + (1 - determinant M) * oddInverse (cofactor M))

private theorem complete_det (M : Mat t) (hM : (reduce t).mapMatrix M = 1) :
    (complete M).det = 1 := by
  rw [← determinant_eq_det, complete, determinant_replaceLast, add_sub_cancel_left]
  rw [mul_left_comm (cofactor M), mul_oddInverse (cofactor M) (reduce_cofactor M hM), mul_one]
  ring

private theorem reduce_complete (M : Mat t) (hM : (reduce t).mapMatrix M = 1) :
    (reduce t).mapMatrix (complete M) = 1 := by
  have h i j : reduce t (M i j) = (1 : Matrix (Fin 3) (Fin 3) (ZMod 2)) i j :=
    congrFun (congrFun hM i) j
  have hdet : reduce t (determinant M) = 1 := by
    rw [determinant_eq_det, (reduce t).map_det, hM, Matrix.det_one]
  ext i j
  change reduce t (replaceLast M _ i j) = _
  by_cases heq : i = 2 ∧ j = 2
  · obtain ⟨rfl, rfl⟩ := heq
    simp [replaceLast, h, hdet]
  · rw [replaceLast, if_neg heq, h]

/-- Decode a row-major address as an element of the exact seed subgroup. -/
def toGroup (d : Digits t) : Group (Fin 3) t :=
  ⟨⟨complete (freeMatrix d), complete_det _ (reduce_freeMatrix d)⟩,
    (mem_seed_iff _).mpr (reduce_complete _ (reduce_freeMatrix d))⟩

theorem toGroup_entry (d : Digits t) (i j : Fin 3) :
    (toGroup d).val.val i j =
      if i = 2 ∧ j = 2 then
        freeMatrix d 2 2 + (1 - determinant (freeMatrix d)) * oddInverse (cofactor (freeMatrix d))
      else freeMatrix d i j := rfl

private def row (i : Fin 8) : Fin 3 := ⟨i.val / 3, by omega⟩
private def col (i : Fin 8) : Fin 3 := ⟨i.val % 3, by omega⟩

private theorem row_col_value (i : Fin 8) : 3 * (row i).val + (col i).val = i.val := by
  change 3 * (i.val / 3) + i.val % 3 = i.val
  omega

private theorem row_col_ne_last (i : Fin 8) : ¬ (row i = 2 ∧ col i = 2) := by
  intro h
  have h' := row_col_value i
  rw [h.1, h.2] at h'
  change 8 = i.val at h'
  omega

private def ofMatrix (M : Mat t) (hM : (reduce t).mapMatrix M = 1) : Digits t :=
  fun i => (evenDigitEquiv t).symm ⟨M (row i) (col i) - (1 : Mat t) (row i) (col i), by
    have h : reduce t (M (row i) (col i)) =
        (1 : Matrix (Fin 3) (Fin 3) (ZMod 2)) (row i) (col i) :=
      congrFun (congrFun hM (row i)) (col i)
    rw [map_sub, h, reduce_identity_entry, sub_self]⟩

private theorem ofMatrix_congr {M N : Mat t} (h : M = N)
    (hM : (reduce t).mapMatrix M = 1) (hN : (reduce t).mapMatrix N = 1) :
    ofMatrix M hM = ofMatrix N hN := by
  subst N
  rfl

def ofGroup (g : Group (Fin 3) t) : Digits t :=
  ofMatrix g.val.val ((mem_seed_iff _).mp g.property)

private theorem ofMatrix_doubled (M : Mat t) (hM : (reduce t).mapMatrix M = 1) (i : Fin 8) :
    (evenDigitEquiv t (ofMatrix M hM i)).val =
      M (row i) (col i) - (1 : Mat t) (row i) (col i) :=
  congrArg Subtype.val ((evenDigitEquiv t).apply_symm_apply _)

theorem ofGroup_toGroup (d : Digits t) : ofGroup (toGroup d) = d := by
  funext i
  apply (evenDigitEquiv t).injective
  apply Subtype.ext
  rw [ofGroup, ofMatrix_doubled]
  change replaceLast (freeMatrix d) _ (row i) (col i) -
    (1 : Mat t) (row i) (col i) = _
  rw [replaceLast, if_neg (row_col_ne_last i), freeMatrix]
  rw [row_col_value, dif_pos i.isLt, add_sub_cancel_left]

private theorem replaceLast_eq_of_free (M N : Mat t)
    (h : ∀ i j, ¬ (i = 2 ∧ j = 2) → M i j = N i j) :
    replaceLast M (N 2 2) = N := by
  ext i j
  by_cases h' : i = 2 ∧ j = 2
  · obtain ⟨rfl, rfl⟩ := h'
    simp [replaceLast]
  · rw [replaceLast, if_neg h', h i j h']

private theorem group_eq_of_free {g g' : Group (Fin 3) t}
    (h : ∀ i j, ¬ (i = 2 ∧ j = 2) → g.val.val i j = g'.val.val i j) : g = g' := by
  let M : Mat t := g.val.val
  let N : Mat t := g'.val.val
  have hrep : replaceLast M (N 2 2) = N := replaceLast_eq_of_free M N h
  have hunit := mul_oddInverse (cofactor M) (reduce_cofactor M ((mem_seed_iff _).mp g.property))
  have hd : cofactor M * (N 2 2 - M 2 2) = 0 := by
    have he := determinant_replaceLast M (N 2 2)
    have hM : M.det = 1 := g.val.property
    have hN : N.det = 1 := g'.val.property
    rw [hrep, determinant_eq_det, determinant_eq_det, hM, hN] at he
    exact add_left_cancel (he.symm.trans (add_zero _).symm)
  have hlast : N 2 2 = M 2 2 := by
    apply sub_eq_zero.mp
    rw [← one_mul (N 2 2 - M 2 2), ← hunit, mul_right_comm, hd, zero_mul]
  apply Subtype.ext
  apply Subtype.ext
  ext i j
  by_cases h' : i = 2 ∧ j = 2
  · obtain ⟨rfl, rfl⟩ := h'
    exact hlast.symm
  · exact h i j h'

theorem toGroup_ofGroup (g : Group (Fin 3) t) : toGroup (ofGroup g) = g := by
  apply group_eq_of_free
  intro i j hij
  have hb : 3 * i.val + j.val < 8 := by
    have hi : i.val < 3 := i.isLt
    have hj : j.val < 3 := j.isLt
    have h' : ¬ (i.val = 2 ∧ j.val = 2) := by
      rintro ⟨hi', hj'⟩
      exact hij ⟨Fin.ext hi', Fin.ext hj'⟩
    omega
  let k : Fin 8 := ⟨3 * i.val + j.val, hb⟩
  have hr : row k = i := by
    apply Fin.ext
    change (3 * i.val + j.val) / 3 = i.val
    have := j.isLt
    omega
  have hc : col k = j := by
    apply Fin.ext
    change (3 * i.val + j.val) % 3 = j.val
    have := j.isLt
    omega
  change replaceLast (freeMatrix (ofGroup g)) _ i j = g.val.val i j
  rw [replaceLast, if_neg hij, freeMatrix, dif_pos hb]
  change (1 : Mat t) i j + (evenDigitEquiv t (ofGroup g k)).val = g.val.val i j
  rw [ofGroup, ofMatrix_doubled, hr, hc]
  ring

def equiv (t : ℕ) : Digits t ≃ Group (Fin 3) t where
  toFun := toGroup
  invFun := ofGroup
  left_inv := ofGroup_toGroup
  right_inv := toGroup_ofGroup

/-- The enumeration runs through integer addresses in increasing order. -/
def ordinalDigits (t : ℕ) : Ordinal t ≃ Digits t :=
  (finCongr (by rw [← pow_mul]; congr 1; omega :
    2 ^ (8 * t) = (2 ^ t) ^ 8)).trans finFunctionFinEquiv.symm

def ordinalEquiv (t : ℕ) : Ordinal t ≃ Group (Fin 3) t :=
  (ordinalDigits t).trans (equiv t)

theorem ordinal_bit_length (i : Ordinal t) : Nat.size i.val ≤ 8 * t :=
  Nat.size_le.mpr i.isLt

theorem residue_bit_length (a : Coeff t) : Nat.size a.val ≤ t + 1 :=
  Nat.size_le.mpr a.val_lt

def product {R : Type*} [Add R] [Mul R] (M N : Matrix (Fin 3) (Fin 3) R) :
    Matrix (Fin 3) (Fin 3) R :=
  fun i j => M i 0 * N 0 j + M i 1 * N 1 j + M i 2 * N 2 j

theorem product_eq_mul (M N : Mat t) : product M N = M * N := by
  ext i j
  simp [product, Matrix.mul_apply, Fin.sum_univ_succ, add_assoc]

def adjugate {R : Type*} [Add R] [Mul R] [Sub R] [Neg R] (M : Matrix (Fin 3) (Fin 3) R) :
    Matrix (Fin 3) (Fin 3) R :=
  !![M 1 1 * M 2 2 - M 1 2 * M 2 1,
      -(M 0 1 * M 2 2) + M 0 2 * M 2 1,
      M 0 1 * M 1 2 - M 0 2 * M 1 1;
      -(M 1 0 * M 2 2) + M 1 2 * M 2 0,
      M 0 0 * M 2 2 - M 0 2 * M 2 0,
      -(M 0 0 * M 1 2) + M 0 2 * M 1 0;
      M 1 0 * M 2 1 - M 1 1 * M 2 0,
      -(M 0 0 * M 2 1) + M 0 1 * M 2 0,
      M 0 0 * M 1 1 - M 0 1 * M 1 0]

theorem adjugate_eq_inv (g : Group (Fin 3) t) : adjugate g.val.val = (g⁻¹).val.val :=
  (Matrix.adjugate_fin_three _).symm

def multiply (d e : Digits t) : Digits t :=
  ofMatrix (product (toGroup d).val.val (toGroup e).val.val) (by
    rw [product_eq_mul]
    exact (mem_seed_iff _).mp ((toGroup d) * (toGroup e)).property)

theorem multiply_eq (d e : Digits t) :
    multiply d e = ofGroup (toGroup d * toGroup e) :=
  ofMatrix_congr (product_eq_mul _ _) _ _

theorem toGroup_multiply (d e : Digits t) :
    toGroup (multiply d e) = toGroup d * toGroup e := by
  rw [multiply_eq, toGroup_ofGroup]

def invert (d : Digits t) : Digits t :=
  ofMatrix (adjugate (toGroup d).val.val) (by
    rw [adjugate_eq_inv]
    exact (mem_seed_iff _).mp ((toGroup d)⁻¹).property)

theorem invert_eq (d : Digits t) : invert d = ofGroup ((toGroup d)⁻¹) :=
  ofMatrix_congr (adjugate_eq_inv _) _ _

theorem toGroup_invert (d : Digits t) : toGroup (invert d) = (toGroup d)⁻¹ := by
  rw [invert_eq, toGroup_ofGroup]

def ordinalMultiply (i j : Ordinal t) : Ordinal t :=
  (ordinalDigits t).symm (multiply (ordinalDigits t i) (ordinalDigits t j))

theorem ordinalEquiv_multiply (i j : Ordinal t) :
    ordinalEquiv t (ordinalMultiply i j) = ordinalEquiv t i * ordinalEquiv t j := by
  change toGroup (ordinalDigits t ((ordinalDigits t).symm _)) =
    toGroup (ordinalDigits t i) * toGroup (ordinalDigits t j)
  rw [Equiv.apply_symm_apply, toGroup_multiply]

def ordinalInvert (i : Ordinal t) : Ordinal t :=
  (ordinalDigits t).symm (invert (ordinalDigits t i))

theorem ordinalEquiv_invert (i : Ordinal t) :
    ordinalEquiv t (ordinalInvert i) = (ordinalEquiv t i)⁻¹ := by
  change toGroup (ordinalDigits t ((ordinalDigits t).symm _)) = (toGroup (ordinalDigits t i))⁻¹
  rw [Equiv.apply_symm_apply, toGroup_invert]

end QLDPCEncoding.CongruenceSeed.SLThreeAddress
