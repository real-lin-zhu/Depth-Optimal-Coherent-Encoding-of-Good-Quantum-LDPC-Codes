import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.PGroup
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup

/-!
# Addresses for the level-two congruence seeds

The congruence subgroup consists of determinant-one matrices reducing to
the identity. All entries except the last diagonal entry are free in
their prescribed parity classes. The last entry is fixed by the Schur
complement of the leading principal block.
-/

namespace QLDPCEncoding.CongruenceSeed

open Matrix

abbrev Coeff (t : ℕ) := ZMod (2 ^ (t + 1))

def reduce (t : ℕ) : Coeff t →+* ZMod 2 :=
  ZMod.castHom (show 2 ∣ 2 ^ (t + 1) from ⟨2 ^ t, by rw [pow_succ, Nat.mul_comm]⟩) _

abbrev EvenEntry (t : ℕ) := {x : Coeff t // reduce t x = 0}

theorem isUnit_of_reduce_eq_one {t : ℕ} {x : Coeff t} (h : reduce t x = 1) : IsUnit x := by
  have hx : (x.val : ZMod 2) = 1 := by
    rw [← map_natCast (reduce t), ZMod.natCast_zmod_val]
    exact h
  have hcop := (ZMod.natCast_eq_one_iff_odd.mp hx).coprime_two_right
  rw [← ZMod.natCast_zmod_val x, ZMod.isUnit_iff_coprime]
  exact hcop.pow_right _

/-- Multiplication by two identifies the level-`t` digits with the
even residues at level `t+1`. -/
def evenDigitEquiv (t : ℕ) : Fin (2 ^ t) ≃ EvenEntry t where
  toFun u := ⟨(2 * u.val : ℕ), by
    rw [map_natCast, Nat.cast_mul, Nat.cast_two]
    simp [show (2 : ZMod 2) = 0 by decide]⟩
  invFun x := ⟨x.1.val / 2, by
    apply (Nat.div_lt_iff_lt_mul (by decide : 0 < 2)).mpr
    simpa only [pow_succ] using x.1.val_lt⟩
  left_inv u := by
    apply Fin.ext
    change ((2 * u.val : ℕ) : Coeff t).val / 2 = u.val
    have hu : 2 * u.val < 2 ^ (t + 1) := by
      rw [pow_succ, Nat.mul_comm 2]
      exact Nat.mul_lt_mul_of_pos_right u.isLt (by decide)
    rw [ZMod.val_natCast_of_lt hu]
    omega
  right_inv x := by
    apply Subtype.ext
    change ((2 * (x.1.val / 2) : ℕ) : Coeff t) = x.1
    have hx : (x.1.val : ZMod 2) = 0 := by
      rw [← map_natCast (reduce t), ZMod.natCast_zmod_val]
      exact x.2
    obtain ⟨n, hn⟩ := even_iff_two_dvd.mp (ZMod.natCast_eq_zero_iff_even.mp hx)
    rw [show 2 * (x.1.val / 2) = x.1.val by omega, ZMod.natCast_zmod_val]

variable {I : Type*} [Fintype I] [DecidableEq I] {t : ℕ}

/-- The actual subgroup of the special linear group used as a seed. -/
abbrev Group (I : Type*) [Fintype I] [DecidableEq I] (t : ℕ) :=
  ↥(Matrix.SpecialLinearGroup.map (n := I) (reduce t)).ker

theorem mem_seed_iff (g : Matrix.SpecialLinearGroup I (Coeff t)) :
    g ∈ (Matrix.SpecialLinearGroup.map (n := I) (reduce t)).ker ↔
      (reduce t).mapMatrix (g : Matrix I I (Coeff t)) = 1 :=
  ⟨fun h => congrArg Subtype.val h, fun h => Subtype.ext h⟩

noncomputable section

private def complete (A : Matrix I I (Coeff t)) (B : Matrix I (Fin 1) (Coeff t))
    (C : Matrix (Fin 1) I (Coeff t)) : Matrix (I ⊕ Fin 1) (I ⊕ Fin 1) (Coeff t) :=
  Matrix.fromBlocks A B C (Matrix.of (fun (_ _ : Fin 1) => A⁻¹.det) + C * A⁻¹ * B)

private theorem det_complete (A : Matrix I I (Coeff t)) (B : Matrix I (Fin 1) (Coeff t))
    (C : Matrix (Fin 1) I (Coeff t)) (hA : IsUnit A.det) : (complete A B C).det = 1 := by
  let := Matrix.invertibleOfIsUnitDet A hA
  rw [complete, Matrix.det_fromBlocks₁₁, Matrix.invOf_eq_nonsing_inv, add_sub_cancel_right,
    Matrix.det_fin_one]
  change A.det * A⁻¹.det = 1
  exact (mul_comm _ _).trans (Matrix.det_nonsing_inv_mul_det A hA)

private theorem det_unit_of_map_eq_one (A : Matrix I I (Coeff t))
    (hA : (reduce t).mapMatrix A = 1) : IsUnit A.det :=
  isUnit_of_reduce_eq_one (by rw [(reduce t).map_det, hA, Matrix.det_one])

private theorem reduce_complete (A : Matrix I I (Coeff t)) (B : Matrix I (Fin 1) (Coeff t))
    (C : Matrix (Fin 1) I (Coeff t)) (hA : (reduce t).mapMatrix A = 1)
    (hB : B.map (reduce t) = 0) (hC : C.map (reduce t) = 0) :
    (reduce t).mapMatrix (complete A B C) = 1 := by
  have hdet : reduce t A.det = 1 := by rw [(reduce t).map_det, hA, Matrix.det_one]
  have hinv : reduce t A⁻¹.det = 1 := by
    have h := congrArg (reduce t) (Matrix.det_nonsing_inv_mul_det A (det_unit_of_map_eq_one A hA))
    simpa only [map_mul, hdet, mul_one, map_one] using h
  have hterm : (C * A⁻¹ * B).map (reduce t) = 0 := by
    rw [Matrix.map_mul, hB, Matrix.mul_zero]
  have hD : (Matrix.of (fun (_ _ : Fin 1) => A⁻¹.det) +
      C * A⁻¹ * B).map (reduce t) = 1 := by
    apply Matrix.ext
    intro i j
    rw [Subsingleton.elim j i]
    simp only [Matrix.map_apply, Matrix.add_apply, Matrix.of_apply, map_add, hinv, Matrix.one_apply_eq]
    have h := congr_fun (congr_fun hterm i) i
    change reduce t ((C * A⁻¹ * B) i i) = 0 at h
    rw [h, add_zero]
  change (complete A B C).map (reduce t) = 1
  rw [complete, Matrix.fromBlocks_map, hB, hC, hD]
  change Matrix.fromBlocks ((reduce t).mapMatrix A) 0 0 1 = 1
  rw [hA, Matrix.fromBlocks_one]

private theorem eq_complete_of_det_one (A : Matrix I I (Coeff t)) (B : Matrix I (Fin 1) (Coeff t))
    (C : Matrix (Fin 1) I (Coeff t)) (D : Matrix (Fin 1) (Fin 1) (Coeff t))
    (hA : IsUnit A.det) (hd : (Matrix.fromBlocks A B C D).det = 1) :
    Matrix.fromBlocks A B C D = complete A B C := by
  let := Matrix.invertibleOfIsUnitDet A hA
  rw [Matrix.det_fromBlocks₁₁, Matrix.invOf_eq_nonsing_inv, Matrix.det_fin_one, Matrix.sub_apply] at hd
  have hentry : D 0 0 - (C * A⁻¹ * B) 0 0 = A⁻¹.det := calc
    _ = A⁻¹.det * (A.det * (D 0 0 - (C * A⁻¹ * B) 0 0)) := by
      rw [← mul_assoc, Matrix.det_nonsing_inv_mul_det A hA, one_mul]
    _ = _ := by rw [hd, mul_one]
  have hD : D = Matrix.of (fun (_ _ : Fin 1) => A⁻¹.det) + C * A⁻¹ * B := by
    apply Matrix.ext
    intro i j
    rw [Subsingleton.elim i (0 : Fin 1), Subsingleton.elim j (0 : Fin 1)]
    exact sub_eq_iff_eq_add.mp hentry
  simp only [complete, hD]

private abbrev Entries (I : Type*) (t : ℕ) :=
  (I → I → EvenEntry t) × (I → EvenEntry t) × (I → EvenEntry t)

private def fromEntries (p : Entries I t) : Group (I ⊕ Fin 1) t := by
  let A : Matrix I I (Coeff t) := 1 + Matrix.of (fun i j => (p.1 i j).1)
  let B : Matrix I (Fin 1) (Coeff t) := fun i _ => (p.2.1 i).1
  let C : Matrix (Fin 1) I (Coeff t) := fun _ j => (p.2.2 j).1
  have hA : (reduce t).mapMatrix A = 1 := by
    have hp : (reduce t).mapMatrix (Matrix.of fun i j => (p.1 i j).1) = 0 :=
      Matrix.ext fun i j => (p.1 i j).2
    change (reduce t).mapMatrix (1 + Matrix.of (fun i j => (p.1 i j).1)) = 1
    rw [map_add, map_one, hp, add_zero]
  exact ⟨⟨complete A B C, det_complete A B C (det_unit_of_map_eq_one A hA)⟩,
    (mem_seed_iff _).mpr (reduce_complete A B C hA
      (Matrix.ext fun i _ => (p.2.1 i).2) (Matrix.ext fun _ j => (p.2.2 j).2))⟩

private theorem fromEntries_injective : Function.Injective (fromEntries (I := I) (t := t)) := by
  intro x y h
  have hmat := congrArg (fun g : Group (I ⊕ Fin 1) t => g.1.1) h
  change complete (1 + Matrix.of (fun i j => (x.1 i j).1)) (fun i _ => (x.2.1 i).1) (fun _ j => (x.2.2 j).1) =
    complete (1 + Matrix.of (fun i j => (y.1 i j).1)) (fun i _ => (y.2.1 i).1) (fun _ j => (y.2.2 j).1) at hmat
  obtain ⟨hA, hB, hC, _⟩ := Matrix.fromBlocks_inj.mp hmat
  have hA' := add_left_cancel hA
  exact Prod.ext (funext fun i => funext fun j => Subtype.ext (congr_fun (congr_fun hA' i) j))
    (Prod.ext (funext fun i => Subtype.ext (congr_fun (congr_fun hB i) 0))
      (funext fun j => Subtype.ext (congr_fun (congr_fun hC 0) j)))

private theorem fromEntries_surjective : Function.Surjective (fromEntries (I := I) (t := t)) := by
  intro g
  let G : Matrix (I ⊕ Fin 1) (I ⊕ Fin 1) (Coeff t) := g.1.1
  let A := G.toBlocks₁₁
  let B := G.toBlocks₁₂
  let C := G.toBlocks₂₁
  let D := G.toBlocks₂₂
  have hG : Matrix.fromBlocks A B C D = G := Matrix.fromBlocks_toBlocks G
  have hred := (mem_seed_iff g.1).mp g.2
  have hblocks : Matrix.fromBlocks (A.map (reduce t)) (B.map (reduce t))
      (C.map (reduce t)) (D.map (reduce t)) = Matrix.fromBlocks 1 0 0 1 := by
    rw [← Matrix.fromBlocks_map, hG, Matrix.fromBlocks_one]
    exact hred
  obtain ⟨hA, hB, hC, _⟩ := Matrix.fromBlocks_inj.mp hblocks
  have hdiff : (reduce t).mapMatrix (A - 1) = 0 := by
    rw [map_sub, map_one]
    change (A.map (reduce t)) - 1 = 0
    rw [hA, sub_self]
  let p : Entries I t :=
    (fun i j => ⟨(A - 1) i j, congr_fun (congr_fun hdiff i) j⟩,
     fun i => ⟨B i 0, congr_fun (congr_fun hB i) 0⟩,
     fun j => ⟨C 0 j, congr_fun (congr_fun hC 0) j⟩)
  refine ⟨p, Subtype.ext (Subtype.ext ?_)⟩
  change complete (1 + (A - 1)) (fun i _ => B i 0) (fun _ j => C 0 j) = G
  have hB' : (fun i _ => B i 0) = B := funext fun i => funext fun j => congrArg (B i) (Subsingleton.elim _ _)
  have hC' : (fun _ j => C 0 j) = C := funext fun i => funext fun j => congrArg (fun k => C k j) (Subsingleton.elim _ _)
  rw [add_comm 1, sub_add_cancel, hB', hC']
  have hdet : (Matrix.fromBlocks A B C D).det = 1 := by
    rw [hG]
    exact g.1.2
  exact (eq_complete_of_det_one A B C D (det_unit_of_map_eq_one A hA) hdet).symm.trans hG

/-- An address gives the deviations of all free entries from the
identity, divided by two. The leading principal block has size `I`. -/
def addressEquiv (I : Type*) [Fintype I] [DecidableEq I] (t : ℕ) :
    ((I → I → Fin (2 ^ t)) × (I → Fin (2 ^ t)) × (I → Fin (2 ^ t))) ≃ Group (I ⊕ Fin 1) t :=
  (Equiv.prodCongr (Equiv.piCongrRight fun _ => Equiv.piCongrRight fun _ => evenDigitEquiv t)
    (Equiv.prodCongr (Equiv.piCongrRight fun _ => evenDigitEquiv t)
      (Equiv.piCongrRight fun _ => evenDigitEquiv t))).trans
        (Equiv.ofBijective fromEntries ⟨fromEntries_injective, fromEntries_surjective⟩)

/-- The group with one distinguished final row and column has one
binary digit per level for each free matrix entry. -/
theorem card_group (I : Type*) [Fintype I] [DecidableEq I] (t : ℕ) :
    Nat.card (Group (I ⊕ Fin 1) t) =
      2 ^ ((Fintype.card I ^ 2 + 2 * Fintype.card I) * t) := by
  rw [← Nat.card_congr (addressEquiv I t), Nat.card_eq_fintype_card]
  simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, ← pow_add, ← pow_mul]
  congr 1
  ring

variable {J : Type*} [Fintype J] [DecidableEq J]

private def reindexElement (e : I ≃ J) (g : Group I t) : Group J t := by
  let A : Matrix I I (Coeff t) := g.1.1
  have hdet : (Matrix.reindex e e A).det = 1 := (Matrix.det_reindex_self e A).trans g.1.2
  have hred := (mem_seed_iff g.1).mp g.2
  refine ⟨⟨Matrix.reindex e e A, hdet⟩, (mem_seed_iff _).mpr ?_⟩
  change Matrix.reindex e e ((reduce t).mapMatrix A) = 1
  rw [hred]
  exact map_one (Matrix.reindexRingEquiv (ZMod 2) e)

/-- Reindexing the rows and columns together preserves the congruence
subgroup and its multiplication. -/
def reindexGroup (e : I ≃ J) : Group I t ≃* Group J t where
  toFun := reindexElement e
  invFun := reindexElement e.symm
  left_inv g := Subtype.ext (Subtype.ext ((Matrix.reindex e e).left_inv g.1.1))
  right_inv g := Subtype.ext (Subtype.ext ((Matrix.reindex e e).right_inv g.1.1))
  map_mul' g h := Subtype.ext (Subtype.ext (map_mul (Matrix.reindexRingEquiv (Coeff t) e) g.1.1 h.1.1))

/-- The level-two congruence subgroup of `SL_(N+1)` has order
`2 ^ (((N+1)^2-1) * t)`. -/
theorem card_group_fin_succ (N t : ℕ) :
    Nat.card (Group (Fin (N + 1)) t) = 2 ^ (((N + 1) ^ 2 - 1) * t) := by
  rw [← Nat.card_congr (reindexGroup (t := t) (finSumFinEquiv (m := N) (n := 1))).toEquiv,
    card_group, Fintype.card_fin]
  have h : (N + 1) ^ 2 = N ^ 2 + 2 * N + 1 := by ring
  rw [h, Nat.add_sub_cancel]

theorem isPGroup_fin_succ (N t : ℕ) : IsPGroup 2 (Group (Fin (N + 1)) t) :=
  IsPGroup.of_card (card_group_fin_succ N t)

private def finOneFunEquiv (α : Type*) : (Fin 1 → α) ≃ α where
  toFun f := f 0
  invFun a _ := a
  left_inv f := funext fun i => congrArg f (Subsingleton.elim (0 : Fin 1) i)
  right_inv _ := rfl

/-- Three level-`t` digits are precisely the addresses of the
two-dimensional congruence seed. -/
def slTwoAddressEquiv (t : ℕ) :
    (Fin (2 ^ t) × Fin (2 ^ t) × Fin (2 ^ t)) ≃ Group (Fin 2) t :=
  let e := finOneFunEquiv (Fin (2 ^ t))
  let f := finOneFunEquiv (Fin 1 → Fin (2 ^ t))
  (Equiv.prodCongr (f.trans e).symm (Equiv.prodCongr e.symm e.symm)).trans
    ((addressEquiv (Fin 1) t).trans (reindexGroup finSumFinEquiv).toEquiv)

/-- The explicit matrix read from an address. The last diagonal entry
solves the determinant equation with the odd upper-left entry. -/
theorem slTwoAddressEquiv_matrix (t : ℕ) (p : Fin (2 ^ t) × Fin (2 ^ t) × Fin (2 ^ t)) :
    let a : Coeff t := 1 + ((2 * p.1.val : ℕ) : Coeff t)
    let b : Coeff t := ((2 * p.2.1.val : ℕ) : Coeff t)
    let c : Coeff t := ((2 * p.2.2.val : ℕ) : Coeff t)
    (slTwoAddressEquiv t p).1.1 = !![a, b; c, (1 + b * c) * a⁻¹] := by
  let a : Coeff t := 1 + ((2 * p.1.val : ℕ) : Coeff t)
  let b : Coeff t := ((2 * p.2.1.val : ℕ) : Coeff t)
  let c : Coeff t := ((2 * p.2.2.val : ℕ) : Coeff t)
  let A := (slTwoAddressEquiv t p).1.1
  change A = !![a, b; c, (1 + b * c) * a⁻¹]
  have h₀₀ : A 0 0 = a := rfl
  have h₀₁ : A 0 1 = b := rfl
  have h₁₀ : A 1 0 = c := rfl
  have hd : A.det = 1 := (slTwoAddressEquiv t p).1.2
  rw [Matrix.det_fin_two, h₀₀, h₀₁, h₁₀] at hd
  have ha : IsUnit a := isUnit_of_reduce_eq_one (by
    change reduce t (1 + (evenDigitEquiv t p.1).1) = 1
    rw [map_add, map_one, (evenDigitEquiv t p.1).2, add_zero])
  have h₁₁ : A 1 1 = (1 + b * c) * a⁻¹ := calc
    _ = (a⁻¹ * a) * A 1 1 := by rw [ZMod.inv_mul_of_unit a ha, one_mul]
    _ = _ := by rw [mul_assoc, sub_eq_iff_eq_add.mp hd, mul_comm]
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j
  exacts [h₀₀, h₀₁, h₁₀, h₁₁]

end

end QLDPCEncoding.CongruenceSeed
