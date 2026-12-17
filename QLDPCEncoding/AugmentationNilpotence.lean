import QLDPCEncoding.BinaryAugmentation
import Mathlib.GroupTheory.PGroup
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.RepresentationTheory.Basic
import Mathlib.RingTheory.Ideal.Operations

/-!
# Nilpotence of binary augmentation

An invariant line exists in every nonzero binary representation of a
finite 2-group. Passing to its quotient gives an inductive proof of
the augmentation-ideal bound from the implementation appendix.
-/

namespace QLDPCEncoding

universe u v

variable {G : Type u} [Group G]

noncomputable section

/-- The kernel of the coefficient-sum map. -/
def augmentationIdeal (G : Type u) [Group G] : Ideal (MonoidAlgebra Bit G) :=
  RingHom.ker (augmentation (E := G)).toRingHom

instance : (augmentationIdeal G).IsTwoSided :=
  inferInstanceAs ((RingHom.ker (augmentation (E := G)).toRingHom).IsTwoSided)

private theorem acts_on_fixed {V : Type v} [AddCommGroup V] [Module Bit V]
    (ρ : Representation Bit G V) (w : V) (hw : ∀ g, ρ g w = w)
    (a : MonoidAlgebra Bit G) :
    ρ.asAlgebraHom a w = augmentation a • w := by
  induction a using MonoidAlgebra.induction_on with
  | of g => rw [Representation.asAlgebraHom_of, augmentation_of, hw g, one_smul]
  | add x y hx hy => simp [map_add, hx, hy, add_smul]
  | smul c x hx => simp [map_smul, hx, smul_smul, smul_eq_mul]

private theorem action_on_quotient {V : Type v} [AddCommGroup V] [Module Bit V]
    (ρ : Representation Bit G V) (W : Submodule Bit V)
    (hW : ∀ g, W ≤ W.comap (ρ g)) (a : MonoidAlgebra Bit G) (w : V) :
    W.mkQ (ρ.asAlgebraHom a w) = (ρ.quotient W hW).asAlgebraHom a (W.mkQ w) := by
  induction a using MonoidAlgebra.induction_on with
  | of g =>
    simp only [Representation.asAlgebraHom_of]
    rfl
  | add a b ha hb =>
    simp only [map_add, LinearMap.add_apply, ha, hb]
  | smul c a ha =>
    simp only [map_smul, LinearMap.smul_apply, ha]

private theorem exists_fixed_nonzero {V : Type v} [AddCommGroup V] [Module Bit V]
    [Module.Finite Bit V] (hG : IsPGroup 2 G) (ρ : Representation Bit G V)
    (hd : 0 < Module.finrank Bit V) :
    ∃ w : V, w ≠ 0 ∧ ∀ g, ρ g w = w := by
  classical
  let _ : Finite V := Module.finite_of_finite Bit
  let _ : Fintype V := Fintype.ofFinite V
  let _ : MulAction G V :=
    { smul := fun g w => ρ g w
      one_smul := fun w => by
        change (ρ 1) w = w
        rw [map_one]
        rfl
      mul_smul := fun g h w => by
        change (ρ (g * h)) w = (ρ g) ((ρ h) w)
        rw [map_mul, Module.End.mul_apply] }
  have hc : Nat.card V = 2 ^ Module.finrank Bit V := by
    have he := Nat.card_congr (Module.finBasis Bit V).equivFun.toEquiv
    simpa only [Nat.card_fun, Nat.card_eq_fintype_card (α := Bit), ZMod.card, Nat.card_fin] using he
  have hdiv : 2 ∣ Nat.card V := by
    rw [hc, ← Nat.sub_add_cancel hd, pow_succ']
    exact dvd_mul_right _ _
  have hfixed : (0 : V) ∈ MulAction.fixedPoints G V := by
    intro g
    exact map_zero (ρ g)
  rcases hG.exists_fixed_point_of_prime_dvd_card_of_fixed_point V hdiv hfixed with ⟨w, hw, hne⟩
  exact ⟨w, Ne.symm hne, hw⟩

private theorem augmentation_power_annihilates (hG : IsPGroup 2 G) (d : ℕ) :
    ∀ (V : Type v) [AddCommGroup V] [Module Bit V] [Module.Finite Bit V]
      (ρ : Representation Bit G V), Module.finrank Bit V = d →
      augmentationIdeal G ^ d ≤ RingHom.ker ρ.asAlgebraHom.toRingHom := by
  classical
  induction d using Nat.strong_induction_on with
  | h d ih =>
    intro V _ _ _ ρ hd
    by_cases hd0 : d = 0
    · have hsub : Subsingleton V := Module.finrank_zero_iff.mp (hd.trans hd0)
      intro a _
      change ρ.asAlgebraHom a = 0
      exact LinearMap.ext (fun _ => Subsingleton.elim _ _)
    have hdpos : 0 < Module.finrank Bit V := by omega
    obtain ⟨w, hw0, hw⟩ := exists_fixed_nonzero hG ρ hdpos
    let W : Submodule Bit V := Bit ∙ w
    have hW : ∀ g, W ≤ W.comap (ρ g) := by
      intro g
      apply Submodule.span_le.mpr
      rw [Set.singleton_subset_iff]
      change ρ g w ∈ W
      rw [hw g]
      exact Submodule.subset_span (Set.mem_singleton w)
    have hdim := W.finrank_quotient_add_finrank
    change Module.finrank Bit (V ⧸ W) + Module.finrank Bit W = _ at hdim
    have hWdim : Module.finrank Bit W = 1 := finrank_span_singleton hw0
    rw [hWdim, hd] at hdim
    have hlt : Module.finrank Bit (V ⧸ W) < d := by omega
    have hquot := ih _ hlt (V ⧸ W) (ρ.quotient W hW) rfl
    rw [← hdim, Ideal.IsTwoSided.pow_succ]
    apply Ideal.mul_le.mpr
    intro a ha b hb
    have hb0 : (ρ.quotient W hW).asAlgebraHom b = 0 := hquot hb
    have ha0 : augmentation a = 0 := ha
    change ρ.asAlgebraHom (a * b) = 0
    apply LinearMap.ext
    intro z
    simp only [map_mul, Module.End.mul_apply, LinearMap.zero_apply]
    have hz := action_on_quotient ρ W hW b z
    rw [hb0, LinearMap.zero_apply] at hz
    have hmem : ρ.asAlgebraHom b z ∈ W := (Submodule.Quotient.mk_eq_zero W).mp hz
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hmem
    rw [← hc, map_smul, acts_on_fixed ρ w hw a, ha0, zero_smul, smul_zero]

/-- The augmentation ideal of a finite 2-group vanishes in degree at most its order. -/
theorem augmentationIdeal_pow_card_eq_bot [Finite G] (hG : IsPGroup 2 G) :
    augmentationIdeal G ^ Nat.card G = ⊥ := by
  classical
  let _ : Fintype G := Fintype.ofFinite G
  have hd : Module.finrank Bit (MonoidAlgebra Bit G) = Nat.card G := by
    rw [Module.finrank_eq_card_basis (MonoidAlgebra.basis G Bit), Nat.card_eq_fintype_card]
  apply le_antisymm _ bot_le
  intro a ha
  have hzero : (Representation.ofMulAction Bit G G).asAlgebraHom a = 0 :=
    augmentation_power_annihilates hG (Nat.card G) _ (Representation.ofMulAction Bit G G) hd ha
  have hv := DFunLike.congr_fun hzero (1 : MonoidAlgebra Bit G)
  simpa only [Submodule.mem_bot, Representation.asAlgebraHom_ofMulAction_smul_eq_mul,
    mul_one, LinearMap.zero_apply] using hv

end

end QLDPCEncoding
