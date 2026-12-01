import QLDPCEncoding.EndpointRank
import Mathlib.Data.Matrix.Composition
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.LinearAlgebra.Matrix.Permutation
import Mathlib.Tactic.Group

/-!
# Short periods on a finite group with an elementary abelian subgroup

In the basis of right-module coset representatives, left multiplication
over the group algebra has one nonzero block entry per basis coset.
Augmentation of the subgroup coefficients gives the regular permutation
action of the quotient. Reading the column at the identity coset
recovers every coefficient of the original group-algebra word.
-/

namespace QLDPCEncoding

open scoped Matrix

noncomputable section

variable {G : Type*} [Group G] [Finite G] (E : Subgroup G)

local instance : Fintype (G ⧸ E) := Fintype.ofFinite _
local instance : DecidableEq (G ⧸ E) := Classical.decEq _

private abbrev coset (g : G) : G ⧸ E := QuotientGroup.mk g

private theorem action_baseCoset (g : G) : g • coset E 1 = coset E g := by
  change coset E (g * 1) = coset E g
  rw [mul_one]

private def cosetOffset (g : G) (i j : G ⧸ E) (h : g • j = i) : E :=
  ⟨i.out⁻¹ * g * j.out, by
    rw [mul_assoc, ← QuotientGroup.eq, QuotientGroup.out_eq', ← smul_eq_mul,
      MulAction.Quotient.mk_smul_out, h]⟩

private def cosetEntry (g : G) (i j : G ⧸ E) : MonoidAlgebra Bit E :=
  if h : g • j = i then MonoidAlgebra.of Bit E (cosetOffset E g i j h) else 0

private def cosetAction : G →* Matrix (G ⧸ E) (G ⧸ E) (MonoidAlgebra Bit E) where
  toFun g := Matrix.of (cosetEntry E g)
  map_one' := by
    apply Matrix.ext
    intro i j
    by_cases hij : i = j
    · subst j
      have h : (1 : G) • i = i := one_smul G i
      have hz : cosetOffset E 1 i i h = 1 := by
        apply Subtype.ext
        change i.out⁻¹ * 1 * i.out = 1
        simp
      change cosetEntry E 1 i i = _
      rw [cosetEntry, dif_pos h, hz, map_one, Matrix.one_apply, if_pos rfl]
    · have h : (1 : G) • j ≠ i := by simpa using Ne.symm hij
      change cosetEntry E 1 i j = _
      rw [cosetEntry, dif_neg h, Matrix.one_apply, if_neg hij]
  map_mul' a b := by
    apply Matrix.ext
    intro i j
    let k := b • j
    have hb : b • j = k := rfl
    change cosetEntry E (a * b) i j =
      (Matrix.of (cosetEntry E a) * Matrix.of (cosetEntry E b)) i j
    rw [Matrix.mul_apply, Finset.sum_eq_single k]
    · by_cases ha : a • k = i
      · have hab : (a * b) • j = i := by rw [mul_smul, hb, ha]
        simp only [Matrix.of_apply, cosetEntry, dif_pos ha, dif_pos hb, dif_pos hab]
        rw [← map_mul]
        apply congrArg (MonoidAlgebra.of Bit E)
        apply Subtype.ext
        change i.out⁻¹ * (a * b) * j.out =
          (i.out⁻¹ * a * k.out) * (k.out⁻¹ * b * j.out)
        group
      · have hab : (a * b) • j ≠ i := by rwa [mul_smul, hb]
        simp only [Matrix.of_apply, cosetEntry, dif_neg ha, dif_neg hab, zero_mul]
    · intro l _ hl
      have hl' : b • j ≠ l := fun h => hl (h.symm.trans hb)
      change cosetEntry E a i l * cosetEntry E b l j = 0
      have hz : cosetEntry E b l j = 0 := dif_neg hl'
      rw [hz, mul_zero]
    · simp

/-- The regular action over the subgroup algebra, indexed by quotient cosets. -/
def cosetRegular : MonoidAlgebra Bit G →ₐ[Bit] Matrix (G ⧸ E) (G ⧸ E) (MonoidAlgebra Bit E) :=
  MonoidAlgebra.lift Bit _ G (cosetAction E)

private theorem recover_coset_coefficient (x : MonoidAlgebra Bit G) (g : G) :
    (cosetRegular E x (coset E g) (coset E 1)).coeff
      (cosetOffset E g (coset E g) (coset E 1) (action_baseCoset E g)) = x.coeff g := by
  classical
  induction x using MonoidAlgebra.induction_on with
  | of a =>
    rw [cosetRegular, MonoidAlgebra.lift_of]
    change (cosetEntry E a (coset E g) (coset E 1)).coeff _ =
      (MonoidAlgebra.single a (1 : Bit)).coeff g
    by_cases hq : a • coset E 1 = coset E g
    · rw [cosetEntry, dif_pos hq]
      have hiff : cosetOffset E a (coset E g) (coset E 1) hq =
            cosetOffset E g (coset E g) (coset E 1) (action_baseCoset E g) ↔ a = g := by
        constructor
        · intro h
          have he := congrArg Subtype.val h
          change (coset E g).out⁻¹ * a * (coset E 1).out =
            (coset E g).out⁻¹ * g * (coset E 1).out at he
          exact mul_left_cancel (mul_right_cancel he)
        · intro h
          subst a
          rfl
      change (MonoidAlgebra.single _ (1 : Bit)).coeff _ = _
      simp only [MonoidAlgebra.coeff_single, Finsupp.single_apply, hiff]
    · have hne : a ≠ g := fun h => hq (by subst a; exact action_baseCoset E g)
      rw [cosetEntry, dif_neg hq]
      simp only [MonoidAlgebra.coeff_zero, Finsupp.zero_apply, MonoidAlgebra.coeff_single,
        Finsupp.single_apply, if_neg hne]
  | add x y hx hy =>
    simp only [map_add, Matrix.add_apply, MonoidAlgebra.coeff_add, Finsupp.add_apply, hx, hy]
  | smul a x hx =>
    simp only [map_smul, Matrix.smul_apply, MonoidAlgebra.coeff_smul_apply, hx]

theorem cosetRegular_injective : Function.Injective (cosetRegular E) := by
  intro x y h
  apply MonoidAlgebra.ext
  apply Finsupp.ext
  intro g
  rw [← recover_coset_coefficient E x g, ← recover_coset_coefficient E y g, h]

/-- Address a group element by a chosen coset representative and a subgroup element. -/
def cosetAddressEquiv : (G ⧸ E) × E ≃ G := by
  have hcoset (q : G ⧸ E) (u : E) : coset E (q.out * (u : G)) = q := by
    calc
      _ = coset E q.out := (QuotientGroup.eq.mpr (show q.out⁻¹ * (q.out * (u : G)) ∈ E by simp)).symm
      _ = q := QuotientGroup.out_eq' q
  refine Equiv.ofBijective (fun p : (G ⧸ E) × E => p.1.out * (p.2 : G)) ⟨?_, ?_⟩
  · rintro ⟨q, u⟩ ⟨r, v⟩ h
    change q.out * (u : G) = r.out * (v : G) at h
    have he : q = r := by simpa only [hcoset] using congrArg (coset E) h
    subst r
    exact Prod.ext rfl (Subtype.ext (mul_left_cancel h))
  · intro g
    let q := coset E g
    have he : coset E q.out = coset E g := QuotientGroup.out_eq' q
    exact ⟨(q, ⟨q.out⁻¹ * g, QuotientGroup.eq.mp he⟩), mul_inv_cancel_left q.out g⟩

omit [Finite G] in
@[simp] theorem cosetAddressEquiv_apply (q : G ⧸ E) (u : E) :
    cosetAddressEquiv E (q, u) = q.out * (u : G) := rfl

/-- Collect the coefficients inside each coset as a single subgroup-algebra element. -/
def cosetCoefficients : MonoidAlgebra Bit G →ₗ[Bit] ((G ⧸ E) → MonoidAlgebra Bit E) where
  toFun x q := MonoidAlgebra.ofCoeff (Finsupp.equivFunOnFinite.symm (fun u => x.coeff (q.out * (u : G))))
  map_add' _ _ := by ext; rfl
  map_smul' _ _ := by ext; rfl

@[simp] theorem cosetCoefficients_coeff (x : MonoidAlgebra Bit G) (q : G ⧸ E) (u : E) :
    (cosetCoefficients E x q).coeff u = x.coeff (q.out * (u : G)) := rfl

/-- The coset matrix acts by left multiplication on the grouped coefficients. -/
theorem cosetCoefficients_mul (x y : MonoidAlgebra Bit G) :
    cosetCoefficients E (x * y) = (cosetRegular E x).mulVec (cosetCoefficients E y) := by
  classical
  induction x using MonoidAlgebra.induction_on with
  | of a =>
    funext q
    let r := a⁻¹ • q
    have hr : a • r = q := by simp [r]
    rw [cosetRegular, MonoidAlgebra.lift_of, Matrix.mulVec, dotProduct, Finset.sum_eq_single r]
    · apply MonoidAlgebra.ext
      apply Finsupp.ext
      intro u
      change ((MonoidAlgebra.single a 1) * y).coeff (q.out * (u : G)) =
        (cosetEntry E a q r * cosetCoefficients E y r).coeff u
      rw [cosetEntry, dif_pos hr]
      change ((MonoidAlgebra.single a 1) * y).coeff (q.out * (u : G)) =
        ((MonoidAlgebra.single (cosetOffset E a q r hr) 1) * cosetCoefficients E y r).coeff u
      simp only [MonoidAlgebra.coeff_single_mul_apply, one_mul, cosetCoefficients_coeff]
      congr 1
      change a⁻¹ * (q.out * (u : G)) = r.out * ((q.out⁻¹ * a * r.out)⁻¹ * (u : G))
      group
    · intro s _ hsr
      have hs : a • s ≠ q := fun he => hsr ((MulAction.injective a) (he.trans hr.symm))
      change cosetEntry E a q s * cosetCoefficients E y s = 0
      rw [cosetEntry, dif_neg hs, zero_mul]
    · simp
  | add a b ha hb => rw [add_mul, map_add, ha, hb, map_add, Matrix.add_mulVec]
  | smul k a ha => rw [smul_mul_assoc, map_smul, ha, map_smul, Matrix.smul_mulVec]

section Normal

variable [E.Normal]

private abbrev quotient : G →* G ⧸ E := QuotientGroup.mk' E

/-- The regular permutation action of the quotient group algebra. -/
def quotientRegular : MonoidAlgebra Bit (G ⧸ E) →ₐ[Bit] Matrix (G ⧸ E) (G ⧸ E) Bit :=
  MonoidAlgebra.lift Bit _ _
    ((Matrix.permMatrixHom (R := Bit)).comp (MulAction.toPermHom (G ⧸ E) (G ⧸ E)))

/-- Entrywise pushforward of coefficients to the quotient group. -/
def quotientAlgebra : MonoidAlgebra Bit G →ₐ[Bit] MonoidAlgebra Bit (G ⧸ E) :=
  MonoidAlgebra.mapDomainAlgHom Bit Bit (quotient E)

@[simp] theorem quotientAlgebra_of (a : G) :
    quotientAlgebra E (MonoidAlgebra.of Bit G a) = MonoidAlgebra.of Bit (G ⧸ E) (quotient E a) := by
  exact MonoidAlgebra.mapDomain_single

/-- For a normal subgroup, reducing the coset action gives the
regular permutation representation of the quotient group algebra. -/
theorem augmentation_cosetRegular (x : MonoidAlgebra Bit G) :
    (cosetRegular E x).map (augmentation (E := E)) =
      quotientRegular E (quotientAlgebra E x) := by
  classical
  induction x using MonoidAlgebra.induction_on with
  | of a =>
    rw [cosetRegular, MonoidAlgebra.lift_of, quotientAlgebra_of,
      quotientRegular, MonoidAlgebra.lift_of]
    ext i j
    change augmentation (cosetEntry E a i j) = _
    have h : (quotient E a)⁻¹ * i = j ↔ quotient E a * j = i := by
      exact inv_mul_eq_iff_eq_mul.trans eq_comm
    have hact : a • j = quotient E a * j := by
      induction j using Quotient.inductionOn' <;> rfl
    simp only [MonoidHom.comp_apply, Matrix.permMatrixHom_apply, PEquiv.toMatrix_apply,
      Equiv.toPEquiv_apply]
    change _ = (if j ∈ some ((quotient E a)⁻¹ * i) then 1 else 0)
    by_cases he : quotient E a * j = i
    · rw [cosetEntry, dif_pos (hact.trans he), augmentation_of, (h.mpr he)]
      simp
    · rw [cosetEntry, dif_neg (fun e => he (hact.symm.trans e)), map_zero]
      simp only [Option.mem_some_iff, if_neg (fun hh => he (h.mp hh))]
  | add x y hx hy =>
    ext i j
    have he : augmentation (cosetRegular E x i j) = quotientRegular E (quotientAlgebra E x) i j :=
      congrFun (congrFun hx i) j
    have he' : augmentation (cosetRegular E y i j) = quotientRegular E (quotientAlgebra E y) i j :=
      congrFun (congrFun hy i) j
    change augmentation (cosetRegular E (x + y) i j) = _
    simp only [map_add, Matrix.add_apply] at he he' ⊢
    rw [he, he']
  | smul a x hx =>
    ext i j
    have he : augmentation (cosetRegular E x i j) = quotientRegular E (quotientAlgebra E x) i j :=
      congrFun (congrFun hx i) j
    change augmentation (cosetRegular E (a • x) i j) = _
    rw [map_smul, Matrix.smul_apply, map_smul, he, map_smul, map_smul, Matrix.smul_apply]

theorem quotientAlgebra_augmentation (x : MonoidAlgebra Bit G) :
    augmentation (quotientAlgebra E x) = augmentation x := by
  induction x using MonoidAlgebra.induction_on with
  | of a => rw [quotientAlgebra_of, augmentation_of, augmentation_of]
  | add x y hx hy => simp only [map_add, hx, hy]
  | smul a x hx => simp only [map_smul, hx]

end Normal

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- Expand a square group-algebra matrix over the subgroup algebra. -/
def expandedRegular :
    Matrix I I (MonoidAlgebra Bit G) →+* Matrix (I × (G ⧸ E)) (I × (G ⧸ E)) (MonoidAlgebra Bit E) :=
  (Matrix.compRingEquiv I (G ⧸ E) (MonoidAlgebra Bit E)).toRingHom.comp
    (cosetRegular E).toRingHom.mapMatrix

private theorem expandedRegular_injective : Function.Injective (expandedRegular E (I := I)) := by
  intro A B h
  let f := Matrix.compRingEquiv I (G ⧸ E) (MonoidAlgebra Bit E)
  change f ((cosetRegular E).toRingHom.mapMatrix A) =
    f ((cosetRegular E).toRingHom.mapMatrix B) at h
  have he := f.injective h
  apply Matrix.ext
  intro i j
  exact cosetRegular_injective E (congrFun (congrFun he i) j)

/-- Expansion and quotient reduction commute for a normal subgroup. -/
theorem reduced_expandedRegular [E.Normal] (K : Matrix I I (MonoidAlgebra Bit G)) :
    (expandedRegular E K).map (augmentation (E := E)) =
      Matrix.compRingEquiv I (G ⧸ E) Bit ((quotientRegular E).toRingHom.mapMatrix
        ((quotientAlgebra E).toRingHom.mapMatrix K)) := by
  ext ⟨i, a⟩ ⟨j, b⟩
  exact congrFun (congrFun (augmentation_cosetRegular E (K i j)) a) b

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
  letI : CharP (MonoidAlgebra Bit E) 2 := charP_of_injective_algebraMap (R := Bit) (by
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

end

end QLDPCEncoding
