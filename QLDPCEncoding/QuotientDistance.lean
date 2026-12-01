import QLDPCEncoding.RegularLine
import QEC.Coding.Core.Definitions
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

/-!
# Quotient words lifted to coset indicators

An address value on the quotient is copied throughout its coset.
This intertwines the two regular actions and scales the Hamming weight
by the order of the normal subgroup.
-/

namespace QLDPCEncoding

open QEC.Coding

noncomputable section

variable {G I J : Type*} [Group G] (E : Subgroup G) [E.Normal]

/-- Copy each quotient-coordinate bit across its entire coset. -/
def quotientLift : Line I (G ⧸ E) →ₗ[Bit] Line I G where
  toFun x p := x (p.1, QuotientGroup.mk' E p.2)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem quotientLift_injective : Function.Injective (quotientLift (I := I) E) := by
  intro x y h
  funext ⟨i, q⟩
  obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective E q
  exact congrFun h (i, g)

variable [Fintype G] [Fintype (G ⧸ E)] [Fintype I]

private theorem weight_rows {T : Type*} [Fintype T] (x : Line I T) :
    HammingWeight x = ∑ i : I, HammingWeight (fun a : T => x (i, a)) := by
  simp only [HammingWeight, hammingSupport, Finset.card_filter, Fintype.sum_prod_type]

private theorem weight_card {T : Type*} [Fintype T] (x : Bits T) :
    HammingWeight x = Fintype.card {j // x j ≠ 0} := by
  rw [Fintype.card_subtype]
  rfl

theorem quotientLift_weight (x : Line I (G ⧸ E)) :
    HammingWeight (quotientLift E x) = Nat.card E * HammingWeight x := by
  rw [weight_rows, weight_rows, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [weight_card, weight_card]
  let support : Set (G ⧸ E) := {q | x (i, q) ≠ 0}
  have he := Nat.card_congr (QuotientGroup.preimageMkEquivSubgroupProdSet E support)
  rw [Nat.card_prod] at he
  change Nat.card {a : G // quotientLift E x (i, a) ≠ 0} =
    Nat.card E * Nat.card {a : G ⧸ E // x (i, a) ≠ 0} at he
  simpa only [Nat.card_eq_fintype_card (α := {a : G // quotientLift E x (i, a) ≠ 0}),
    Nat.card_eq_fintype_card (α := {a : G ⧸ E // x (i, a) ≠ 0})] using he

private theorem coefficient_mul_lift (x : Line I (G ⧸ E)) (i : I) (g : G)
    (a : MonoidAlgebra Bit G) :
    (a * lineOfCoefficients.symm (quotientLift E x) i).coeff g =
      (quotientAlgebra E a * lineOfCoefficients.symm x i).coeff (QuotientGroup.mk' E g) := by
  induction a using MonoidAlgebra.induction_on with
  | of b =>
    rw [quotientAlgebra_of]
    change ((MonoidAlgebra.single b 1) * _).coeff g =
      ((MonoidAlgebra.single (QuotientGroup.mk' E b) 1) * _).coeff (QuotientGroup.mk' E g)
    simp [quotientLift, ← map_inv, ← map_mul]
  | add a b ha hb =>
    simp only [map_add, add_mul, MonoidAlgebra.coeff_add, Finsupp.add_apply, ha, hb]
  | smul k a ha =>
    simp only [map_smul, smul_mul_assoc, MonoidAlgebra.coeff_smul_apply, ha]

theorem quotientLift_regularLine (M : Matrix J I (MonoidAlgebra Bit G)) (x : Line I (G ⧸ E)) :
    regularLine M (quotientLift E x) = quotientLift E (regularLine (M.map (quotientAlgebra E)) x) := by
  funext ⟨j, g⟩
  change (∑ i, M j i * lineOfCoefficients.symm (quotientLift E x) i).coeff g =
    (∑ i, quotientAlgebra E (M j i) * lineOfCoefficients.symm x i).coeff (QuotientGroup.mk' E g)
  simp only [MonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply, coefficient_mul_lift]

variable [Fintype J]

/-- A nonzero systematic word in the quotient supplies one in the
original code whose total weight is multiplied by the coset size. -/
theorem quotient_systematic_distance_le (A : Matrix J J (MonoidAlgebra Bit G))
    (W : Matrix J I (MonoidAlgebra Bit G)) (d : ℕ)
    (hd : ∀ x : Line I G, x ≠ 0 →
      d ≤ HammingWeight x + HammingWeight (regularLine A (regularLine W x)))
    (z : Line I (G ⧸ E)) (hz : z ≠ 0) :
    d ≤ Nat.card E * (HammingWeight z +
      HammingWeight (regularLine (A.map (quotientAlgebra E)) (regularLine (W.map (quotientAlgebra E)) z))) := by
  have hne : quotientLift E z ≠ 0 := fun h =>
    hz (quotientLift_injective E (h.trans (map_zero (quotientLift E)).symm))
  have h := hd (quotientLift E z) hne
  rw [quotientLift_regularLine, quotientLift_regularLine, quotientLift_weight, quotientLift_weight,
    ← Nat.mul_add] at h
  exact h

/-- Minimum weight of a nonzero free word and its systematic completion. -/
def regularSystematicDistance (A : Matrix J J (MonoidAlgebra Bit G))
    (W : Matrix J I (MonoidAlgebra Bit G)) : ℕ :=
  sInf {k | ∃ z : Line I G, z ≠ 0 ∧
    HammingWeight z + HammingWeight (regularLine A (regularLine W z)) = k}

/-- The minimum systematic distance grows by at most the subgroup order
when passing from quotient addresses to full group addresses. -/
theorem quotient_regularSystematicDistance_le [Nonempty I] (A : Matrix J J (MonoidAlgebra Bit G))
    (W : Matrix J I (MonoidAlgebra Bit G)) :
    regularSystematicDistance A W ≤ Nat.card E *
      regularSystematicDistance (A.map (quotientAlgebra E)) (W.map (quotientAlgebra E)) := by
  let Aq := A.map (quotientAlgebra E)
  let Wq := W.map (quotientAlgebra E)
  let weights : Set ℕ := {k | ∃ z : Line I (G ⧸ E), z ≠ 0 ∧
    HammingWeight z + HammingWeight (regularLine Aq (regularLine Wq z)) = k}
  have hweights : weights.Nonempty := ⟨_, 1, one_ne_zero, rfl⟩
  obtain ⟨z, hz, hw⟩ := Nat.sInf_mem hweights
  have hmin (x : Line I G) (hx : x ≠ 0) : regularSystematicDistance A W ≤
      HammingWeight x + HammingWeight (regularLine A (regularLine W x)) := by
    unfold regularSystematicDistance
    exact Nat.sInf_le ⟨x, hx, rfl⟩
  change regularSystematicDistance A W ≤ Nat.card E * sInf weights
  rw [← hw]
  exact quotient_systematic_distance_le E A W (regularSystematicDistance A W) hmin z hz

/-- The systematic code defined by a pivot inverse satisfies the quotient
distance bound with the inverse of the reduced pivot. -/
theorem quotient_pivot_distance_le [Nonempty I] [DecidableEq J] (M : (Matrix J J (MonoidAlgebra Bit G))ˣ)
    (W : Matrix J I (MonoidAlgebra Bit G)) :
    let Mq := Units.map (quotientAlgebra E).toRingHom.mapMatrix.toMonoidHom M
    regularSystematicDistance (↑M⁻¹ : Matrix J J (MonoidAlgebra Bit G)) W ≤ Nat.card E *
      regularSystematicDistance (↑Mq⁻¹ : Matrix J J (MonoidAlgebra Bit (G ⧸ E))) (W.map (quotientAlgebra E)) :=
  quotient_regularSystematicDistance_le E (↑M⁻¹ : Matrix J J (MonoidAlgebra Bit G)) W

end

end QLDPCEncoding
