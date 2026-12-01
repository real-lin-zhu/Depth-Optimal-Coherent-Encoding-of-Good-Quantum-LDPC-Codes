import QLDPCEncoding.AugmentationNilpotence
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.RingTheory.Nilpotent.Basic

/-!
# The endpoint rank test

In the regular representation, a rectangular matrix over the group
algebra is onto exactly when it has a matrix right inverse. For a
finite 2-group, a right inverse modulo augmentation lifts to an actual
right inverse.
-/

namespace QLDPCEncoding

open scoped Matrix

private theorem surjective_mulVec_iff_rightInverse
    {R I J : Type*} [Semiring R] [Fintype I] [Fintype J] [DecidableEq I]
    (A : Matrix I J R) :
    Function.Surjective A.mulVec ↔ ∃ B : Matrix J I R, A * B = 1 := by
  classical
  constructor
  · intro h
    choose b hb using fun i : I => h (Pi.single i (1 : R))
    refine ⟨Matrix.of (fun j i => b i j), ?_⟩
    ext i k
    have hi := congrFun (hb k) i
    simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct, Matrix.one_apply, Pi.single_apply,
      eq_comm] using hi.symm
  · rintro ⟨B, h⟩ x
    refine ⟨B.mulVec x, ?_⟩
    rw [Matrix.mulVec_mulVec, h, Matrix.one_mulVec]

private theorem pow_entry_mem
    {R I : Type*} [Semiring R] [Fintype I] [DecidableEq I]
    (J : Ideal R) [J.IsTwoSided] (A : Matrix I I R) (hA : ∀ i j, A i j ∈ J)
    (k : ℕ) (i j : I) :
    (A ^ k) i j ∈ J ^ k := by
  induction k generalizing i j with
  | zero => simp [Submodule.pow_zero, Ideal.one_eq_top]
  | succ k ih =>
    rw [pow_succ', Ideal.IsTwoSided.pow_succ, Matrix.mul_apply]
    exact Submodule.sum_mem _ fun s _ => Ideal.mul_mem_mul (hA i s) (ih s j)

variable {G I J : Type*} [Group G] [Finite G] [Fintype I] [Fintype J] [DecidableEq I]

private theorem finiteGroupAlgebra : Finite (MonoidAlgebra Bit G) :=
  Finite.of_equiv (G → Bit)
    (Finsupp.equivFunOnFinite.symm.trans MonoidAlgebra.coeffAddEquiv.symm.toEquiv)

/-- All entries of a matrix with zero augmentation vanish after at most
the nilpotence length of the augmentation ideal many factors. -/
theorem pow_eq_zero_of_augmentationIdeal_power
    (K : Matrix I I (MonoidAlgebra Bit G))
    (hK : K.map (augmentation (E := G)) = 0) (ell : ℕ)
    (h : augmentationIdeal G ^ ell = ⊥) : K ^ ell = 0 := by
  have hentry (i j : I) : K i j ∈ augmentationIdeal G := by
    change augmentation (K i j) = 0
    exact congrFun (congrFun hK i) j
  apply Matrix.ext
  intro i j
  have hz := pow_entry_mem (augmentationIdeal G) K hentry ell i j
  simpa only [h, Submodule.mem_bot, Matrix.zero_apply] using hz

theorem pow_card_eq_zero_of_augmentation
    (hG : IsPGroup 2 G) (K : Matrix I I (MonoidAlgebra Bit G))
    (hK : K.map (augmentation (E := G)) = 0) :
    K ^ Nat.card G = 0 :=
  pow_eq_zero_of_augmentationIdeal_power K hK _ (augmentationIdeal_pow_card_eq_bot hG)

theorem dyadic_period_of_augmentationIdeal_power
    (K : Matrix I I (MonoidAlgebra Bit G)) (hK : K.map (augmentation (E := G)) = 0)
    (ell j : ℕ) (h : augmentationIdeal G ^ ell = ⊥) (hj : ell ≤ 2 ^ j) :
    (1 + K) ^ (2 ^ j : ℕ) = 1 := by
  rw [add_pow_dyadic binary_add_self (Commute.one_left K), one_pow,
    ← Nat.add_sub_of_le hj, pow_add, pow_eq_zero_of_augmentationIdeal_power K hK ell h,
    zero_mul, add_zero]

theorem dyadic_period_of_augmentation
    (hG : IsPGroup 2 G) (K : Matrix I I (MonoidAlgebra Bit G))
    (hK : K.map (augmentation (E := G)) = 0) (j : ℕ)
    (hj : Nat.card G ≤ 2 ^ j) :
    (1 + K) ^ (2 ^ j : ℕ) = 1 :=
  dyadic_period_of_augmentationIdeal_power K hK _ j (augmentationIdeal_pow_card_eq_bot hG) hj

/-- Proposition on endpoint rank, applied to the stacked group-algebra
matrix. On the binary side, surjectivity is full row rank. -/
theorem endpoint_rank_iff_augmentation
    (hG : IsPGroup 2 G) (A : Matrix I J (MonoidAlgebra Bit G)) :
    Function.Surjective A.mulVec ↔
      Function.Surjective (A.map (augmentation (E := G))).mulVec := by
  classical
  rw [surjective_mulVec_iff_rightInverse, surjective_mulVec_iff_rightInverse]
  let f : MonoidAlgebra Bit G →ₐ[Bit] Bit := augmentation
  have hf : (1 : Matrix I I (MonoidAlgebra Bit G)).map f = 1 :=
    Matrix.map_one f (map_zero f) (map_one f)
  constructor
  · rintro ⟨B, hB⟩
    refine ⟨B.map f, ?_⟩
    change A.map f * B.map f = 1
    rw [← Matrix.map_mul, hB, hf]
  · rintro ⟨B₀, hB₀⟩
    let B : Matrix J I (MonoidAlgebra Bit G) := B₀.map (algebraMap Bit _)
    have hB : B.map f = B₀ := by
      apply Matrix.ext
      intro i j
      change f (algebraMap Bit _ (B₀ i j)) = B₀ i j
      rw [f.commutes]
      rfl
    let K : Matrix I I (MonoidAlgebra Bit G) := 1 - A * B
    have hK : K.map f = 0 := by
      change (1 - A * B).map f = 0
      rw [Matrix.map_sub, hf, Matrix.map_mul, hB, hB₀, sub_self]
      exact map_sub f
    have hn : IsNilpotent K := ⟨Nat.card G, pow_card_eq_zero_of_augmentation hG K hK⟩
    have hu : IsUnit (A * B) := by simpa [K] using hn.isUnit_one_sub
    obtain ⟨u, hu⟩ := hu
    refine ⟨B * (↑u⁻¹ : Matrix I I (MonoidAlgebra Bit G)), ?_⟩
    rw [← Matrix.mul_assoc, ← hu, Units.mul_inv]

/-- Invertibility of a square pivot is equivalent to invertibility of its residue. -/
theorem isUnit_iff_isUnit_augmentation (hG : IsPGroup 2 G)
    (A : Matrix I I (MonoidAlgebra Bit G)) :
    IsUnit A ↔ IsUnit (A.map (augmentation (E := G))) := by
  constructor
  · exact fun h => h.map (augmentation (E := G)).toRingHom.mapMatrix
  · intro h
    let : Finite (MonoidAlgebra Bit G) := finiteGroupAlgebra
    obtain ⟨u, hu⟩ := h
    have hsurj : Function.Surjective (A.map (augmentation (E := G))).mulVec := by
      apply (surjective_mulVec_iff_rightInverse _).2
      exact ⟨(↑(u⁻¹) : Matrix I I Bit), by rw [← hu, Units.mul_inv]⟩
    obtain ⟨B, hB⟩ := (surjective_mulVec_iff_rightInverse _).mp
      ((endpoint_rank_iff_augmentation hG A).mpr hsurj)
    exact IsUnit.of_mul_eq_one B hB

/-- A surjective rectangular binary matrix admits a square full-rank
minor using all its rows. -/
theorem exists_binary_column_minor (A : Matrix I J Bit) (hA : Function.Surjective A.mulVec) :
    ∃ columns : I ↪ J, Function.Surjective (A.submatrix id columns).mulVec := by
  classical
  obtain ⟨κ, a, ha, hspan, hli⟩ := exists_linearIndependent' Bit A.col
  letI : Finite κ := Finite.of_injective a ha
  letI : Fintype κ := Fintype.ofFinite κ
  have ht : Submodule.span Bit (Set.range (A.col ∘ a)) = ⊤ := by
    rw [hspan, ← Matrix.range_mulVecLin]
    exact LinearMap.range_eq_top.mpr hA
  have hcard : Fintype.card I = Fintype.card κ := by
    have hd := congrArg (fun S : Submodule Bit (Bits I) => Module.finrank Bit S) ht
    simpa only [finrank_top, Module.finrank_fintype_fun_eq_card] using
      hd.symm.trans (finrank_span_eq_card hli)
  let number := Fintype.equivOfCardEq hcard
  let columns := number.toEmbedding.trans ⟨a, ha⟩
  refine ⟨columns, ?_⟩
  change Function.Surjective (A.submatrix id columns).mulVecLin
  apply LinearMap.range_eq_top.mp
  rw [Matrix.range_mulVecLin]
  have hreindex : (A.submatrix id columns).col = (A.col ∘ a) ∘ number := rfl
  rw [hreindex, ← ht]
  congr 1
  ext v
  constructor
  · rintro ⟨i, rfl⟩
    exact ⟨number i, rfl⟩
  · rintro ⟨k, rfl⟩
    exact ⟨number.symm k, by simp [Function.comp_def]⟩

/-- A square pivot chosen by the residue-field test is invertible over
the group algebra itself. -/
theorem exists_group_column_minor (hG : IsPGroup 2 G) (A : Matrix I J (MonoidAlgebra Bit G))
    (hA : Function.Surjective (A.map (augmentation (E := G))).mulVec) :
    ∃ columns : I ↪ J, IsUnit (A.submatrix id columns) := by
  classical
  obtain ⟨columns, hc⟩ := exists_binary_column_minor _ hA
  obtain ⟨B, hB⟩ := (surjective_mulVec_iff_rightInverse _).mp hc
  exact ⟨columns, (isUnit_iff_isUnit_augmentation hG _).mpr (IsUnit.of_mul_eq_one B hB)⟩

variable [DecidableEq J]

/-- Read the selected pivot coordinates in the order of the endpoint labels. -/
noncomputable def pivotProjection (columns : I ↪ J) : Matrix I J (MonoidAlgebra Bit G) :=
  Matrix.of fun i j => if columns i = j then 1 else 0

theorem pivotProjection_mul_transpose (columns : I ↪ J) :
    pivotProjection (G := G) columns * (pivotProjection (G := G) columns).transpose = 1 := by
  apply Matrix.ext
  intro i j
  rw [Matrix.mul_apply, Finset.sum_eq_single (columns i)]
  · simp [pivotProjection, Matrix.one_apply, columns.injective.eq_iff, eq_comm]
  · intro k _ hk
    simp [pivotProjection, Ne.symm hk]
  · simp

theorem mul_pivotProjection_transpose {K : Type*} (A : Matrix K J (MonoidAlgebra Bit G))
    (columns : I ↪ J) : A * (pivotProjection columns).transpose = A.submatrix id columns := by
  apply Matrix.ext
  intro i j
  rw [Matrix.mul_apply, Finset.sum_eq_single (columns j)]
  · simp [pivotProjection]
  · intro k _ hk
    simp [pivotProjection, Ne.symm hk]
  · simp

theorem pivotProjection_mul {K : Type*} (rows : I ↪ J) (A : Matrix J K (MonoidAlgebra Bit G)) :
    pivotProjection rows * A = A.submatrix rows id := by
  apply Matrix.ext
  intro i j
  rw [Matrix.mul_apply, Finset.sum_eq_single (rows i)]
  · simp [pivotProjection]
  · intro k _ hk
    simp [pivotProjection, Ne.symm hk]
  · simp

/-- Full augmented rank supplies an invertible line change over the
group algebra that moves the stacked endpoints onto selected pivots and
keeps the remaining physical coordinates fixed. -/
theorem stacked_pivots_fix_complement (hG : IsPGroup 2 G) (A : Matrix I J (MonoidAlgebra Bit G))
    (hA : Function.Surjective (A.map (augmentation (E := G))).mulVec) :
    ∃ (columns : I ↪ J) (Q : Matrix J J (MonoidAlgebra Bit G)),
      IsUnit Q ∧ A * Q = pivotProjection columns ∧
        ∀ i ∉ Set.range columns, ∀ j, Q i j = (1 : Matrix J J (MonoidAlgebra Bit G)) i j := by
  let : Finite (MonoidAlgebra Bit G) := finiteGroupAlgebra
  obtain ⟨columns, u, hu⟩ := exists_group_column_minor hG A hA
  let pick := pivotProjection (G := G) columns
  let pad := pick.transpose
  let rest : Matrix J J (MonoidAlgebra Bit G) := 1 - pad * pick
  have hpp : pick * pad = 1 := pivotProjection_mul_transpose columns
  have hp : A * pad = ↑u := (mul_pivotProjection_transpose A columns).trans hu.symm
  have hrest : rest * pad = 0 := by
    rw [show rest = 1 - pad * pick from rfl, Matrix.sub_mul, Matrix.one_mul,
      Matrix.mul_assoc, hpp, Matrix.mul_one, sub_self]
  have hrest' : rest * rest = rest := by
    calc
      _ = rest * (1 - pad * pick) := rfl
      _ = _ := by rw [Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, hrest,
        Matrix.zero_mul, sub_zero]
  let Q : Matrix J J (MonoidAlgebra Bit G) :=
    pad * (↑u⁻¹ : Matrix I I (MonoidAlgebra Bit G)) * (pick - A * rest) + rest
  have hQ : A * Q = pick := by
    simp only [Q, Matrix.mul_add, ← Matrix.mul_assoc, hp, Units.mul_inv,
      Matrix.one_mul, sub_add_cancel]
  have hRQ : rest * Q = rest := by
    simp only [Q, Matrix.mul_add, ← Matrix.mul_assoc, hrest, Matrix.zero_mul, hrest', zero_add]
  have hInv : (pad * A + rest) * Q = 1 := by
    rw [Matrix.add_mul, Matrix.mul_assoc, hQ, hRQ]
    dsimp only [rest]
    abel
  refine ⟨columns, Q, IsUnit.of_mul_eq_one_right _ hInv, hQ, ?_⟩
  intro i hi j
  have hp0 (k : I) : pad i k = 0 := by
    have hne : columns k ≠ i := fun h => hi ⟨k, h⟩
    simp [pad, pick, pivotProjection, hne]
  have hr0 : (pad * pick) i j = 0 := by
    simp [Matrix.mul_apply, hp0]
  have hs0 :
      (pad * (↑u⁻¹ : Matrix I I (MonoidAlgebra Bit G)) * (pick - A * rest)) i j = 0 := by
    rw [Matrix.mul_assoc, Matrix.mul_apply]
    simp [hp0]
  rw [show Q i j =
    (pad * (↑u⁻¹ : Matrix I I (MonoidAlgebra Bit G)) * (pick - A * rest)) i j + rest i j
    from rfl, hs0, zero_add, show rest = 1 - pad * pick from rfl, Matrix.sub_apply, hr0, sub_zero]

/-- The two parts of the full-rank stack can be placed on disjoint pivots. -/
theorem stacked_pivots_of_augmentation (hG : IsPGroup 2 G) (A : Matrix I J (MonoidAlgebra Bit G))
    (hA : Function.Surjective (A.map (augmentation (E := G))).mulVec) :
    ∃ (columns : I ↪ J) (Q : Matrix J J (MonoidAlgebra Bit G)),
      IsUnit Q ∧ A * Q = pivotProjection columns := by
  obtain ⟨columns, Q, hQ, hproj, _⟩ := stacked_pivots_fix_complement hG A hA
  exact ⟨columns, Q, hQ, hproj⟩

end QLDPCEncoding
