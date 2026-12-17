import QLDPCEncoding.RegularLine

/-! Appendix F.3. The short period is used to list the inverse coefficients
classically. It does not set the repetition count of the quantum circuit. -/

namespace QLDPCEncoding
open Polynomial
noncomputable section

section CayleyHamilton

variable {R S ι : Type*} [CommRing R] [CharP R 2] [CommRing S] [IsDomain S]
  [Fintype ι] [DecidableEq ι]

/-- Nilpotence after reduction forces the non-leading characteristic
coefficients into the augmentation kernel. Squaring Cayley–Hamilton then
kills the residual at twice the matrix size. -/
theorem matrix_nilpotent_of_reduction
    (f : R →+* S) (hsq : ∀ a : R, f a = 0 → a ^ 2 = 0)
    (K : Matrix ι ι R) (hred : IsNilpotent (K.map f)) :
    K ^ (2 * Fintype.card ι) = 0 := by
  let p : R[X] := K.charpoly - X ^ Fintype.card ι
  have hmap : p.map f = 0 := by
    have h := (K.map f).isNilpotent_charpoly_sub_pow_of_isNilpotent hred
    have hz := (isNilpotent_iff_eq_zero.mp h)
    simpa [p, Polynomial.map_sub, Polynomial.map_pow, Matrix.charpoly_map] using hz
  have hFrob : p.map (frobenius R 2) = 0 := by
    ext k
    rw [Polynomial.coeff_map, Polynomial.coeff_zero, frobenius_def]
    apply hsq
    rw [← Polynomial.coeff_map, hmap, Polynomial.coeff_zero]
  have hp : p ^ 2 = 0 := by
    rw [← Polynomial.map_frobenius_expand 2, Polynomial.map_expand,
      hFrob, map_zero]
  have hev := congrArg (aeval K : R[X] →ₐ[R] Matrix ι ι R) hp
  simp only [map_pow, map_zero, p, map_sub, Matrix.aeval_self_charpoly,
    Polynomial.aeval_X, zero_sub, neg_sq] at hev
  simpa only [pow_mul, Nat.mul_comm 2] using hev

end CayleyHamilton

section ElementaryAbelian

variable {E : Type*} [CommGroup E]

theorem elementary_square (he : ∀ g : E, g ^ 2 = 1) (x : MonoidAlgebra Bit E) :
    x ^ 2 = (augmentation x ^ 2 : Bit) • (1 : MonoidAlgebra Bit E) := by
  induction x using MonoidAlgebra.induction_on with
  | of g =>
    rw [augmentation_of, one_pow, one_smul, ← map_pow, he, map_one]
  | add x y hx hy =>
    rw [map_add, square_add_of_commute binary_add_self (Commute.all x y),
      square_add_of_commute bit_add_self (Commute.all _ _), hx, hy, add_smul]
  | smul a x hx =>
    rw [_root_.smul_pow, hx, smul_smul, map_smul, smul_eq_mul, mul_pow]

theorem augmentation_square_zero (he : ∀ g : E, g ^ 2 = 1)
    (x : MonoidAlgebra Bit E) (hx : augmentation x = 0) : x ^ 2 = 0 := by
  rw [elementary_square he, hx, zero_pow (by decide), zero_smul]

end ElementaryAbelian

variable {G : Type*} [Group G] [Finite G] (E : Subgroup G)
local instance listingCosetFintype : Fintype (G ⧸ E) := Fintype.ofFinite _
local instance listingCosetDecidableEq : DecidableEq (G ⧸ E) := Classical.decEq _

private theorem cosetRegular_injective : Function.Injective (cosetRegular E) := by
  intro x y h
  have he : cosetCoefficients E x = cosetCoefficients E y := by
    simpa only [mul_one] using (cosetCoefficients_mul E x 1).trans
      ((congrArg (fun M => Matrix.mulVec M (cosetCoefficients E 1)) h).trans
        (cosetCoefficients_mul E y 1).symm)
  apply MonoidAlgebra.ext
  apply Finsupp.ext
  intro g
  obtain ⟨⟨q,u⟩,rfl⟩ := (cosetAddressEquiv E).surjective g
  exact congrArg (fun z : MonoidAlgebra Bit E => z.coeff u) (congrFun he q)

variable {I : Type*} [Fintype I] [DecidableEq I]

private theorem expandedRegular_injective : Function.Injective (expandedRegular E (I := I)) := by
  intro A B h
  let f := Matrix.compRingEquiv I (G ⧸ E) (MonoidAlgebra Bit E)
  change f ((cosetRegular E).toRingHom.mapMatrix A) =
    f ((cosetRegular E).toRingHom.mapMatrix B) at h
  have he := f.injective h
  apply Matrix.ext
  intro i j
  exact cosetRegular_injective E (congrFun (congrFun he i) j)

/-- The short nilpotence bound with the actual subgroup index. -/
theorem subgroup_nilpotence_bound (hG : IsPGroup 2 G) (hE : ∀ e : E, e ^ 2 = 1)
    (K : Matrix I I (MonoidAlgebra Bit G))
    (hK : K.map (augmentation (E := G)) = 0) :
    K ^ (2 * (Fintype.card I * Nat.card (G ⧸ E))) = 0 := by
  have hn : IsNilpotent K := ⟨Nat.card G, pow_card_eq_zero_of_augmentation hG K hK⟩
  have hred : IsNilpotent ((expandedRegular E K).map (augmentation (E := E))) :=
    (hn.map (expandedRegular E)).map (augmentation (E := E)).toRingHom.mapMatrix
  have hinv (x : E) : x⁻¹ = x := by
    have he := hE x
    rw [pow_two, mul_eq_one_iff_eq_inv] at he
    exact he.symm
  let : CommGroup E := { (inferInstance : Group E) with
    mul_comm := fun x y => by
      rw [← hinv (x * y), mul_inv_rev, hinv x, hinv y] }
  let : CharP (MonoidAlgebra Bit E) 2 := charP_of_injective_algebraMap (R := Bit) (by
    intro a b hab
    apply (algebraMap Bit Bit).injective
    simpa only [AlgHom.commutes] using congrArg (augmentation (E := E)) hab) 2
  apply expandedRegular_injective E
  rw [map_pow, map_zero, Nat.card_eq_fintype_card, ← Fintype.card_prod]
  exact matrix_nilpotent_of_reduction augmentation.toRingHom
    (augmentation_square_zero hE) (expandedRegular E K) hred

theorem subgroup_dyadic_period (hG : IsPGroup 2 G) (hE : ∀ e : E, e ^ 2 = 1)
    (K : Matrix I I (MonoidAlgebra Bit G)) (hK : K.map (augmentation (E := G)) = 0)
    (j : ℕ) (hj : 2 * (Fintype.card I * Nat.card (G ⧸ E)) ≤ 2 ^ j) :
    (1 + K) ^ (2 ^ j : ℕ) = 1 := by
  rw [add_pow_dyadic binary_add_self (Commute.one_left K), one_pow,
    ← Nat.add_sub_of_le hj, pow_add, subgroup_nilpotence_bound E hG hE K hK, zero_mul, add_zero]

/-- The classical scan needs strictly fewer than 4rh applications. -/
theorem listingExponent [Nonempty I] (hG : IsPGroup 2 G) (hE : ∀ e : E, e ^ 2 = 1)
    (U : (Matrix I I (MonoidAlgebra Bit G))ˣ)
    (hu : U.val.map (augmentation (E := G)) = 1) :
    let r := Fintype.card I
    let h := Nat.card (G ⧸ E)
    let j := Nat.log 2 (2*(r*h)) + 1
    2^j-1 < 4*r*h ∧ U.val ^ (2^j-1 : ℕ) = (U⁻¹).val := by
  intro r h j
  have hp : 0 < h := Nat.card_pos
  have hr : 0 < r := Fintype.card_pos
  have hK : (U.val-1).map (augmentation (E := G)) = 0 := by
    change (augmentation (E := G)).toRingHom.mapMatrix (U.val-1) = 0
    rw [map_sub,map_one]
    exact sub_eq_zero.mpr hu
  have ht : U.val ^ (2^j : ℕ) = 1 := by
    simpa only [add_sub_cancel] using subgroup_dyadic_period E hG hE _ hK j
      (Nat.lt_pow_succ_log_self (by decide : 1 < 2) _).le
  constructor
  · have hh : 2^j ≤ 4*r*h := by
      unfold j
      rw [pow_succ']
      exact (Nat.mul_le_mul_left 2 (Nat.pow_log_le_self 2
        (show 2*(r*h) ≠ 0 by positivity))).trans_eq (by ring)
    have : 0 < 2^j := by positivity
    omega
  · calc
      _ = U.val^(2^j-1 : ℕ)*(U.val*(U⁻¹).val) := by rw [Units.mul_inv,mul_one]
      _ = _ := by rw [← mul_assoc,← pow_succ,Nat.sub_add_cancel (Nat.succ_le_of_lt (by positivity) : 1 ≤ 2^j),ht,one_mul]

end

end QLDPCEncoding
