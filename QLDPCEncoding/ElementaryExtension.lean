import QLDPCEncoding.ExpanderEdgeCode
import Mathlib.Algebra.Group.Equiv.TypeTags
import Mathlib.FieldTheory.Finiteness
import Mathlib.GroupTheory.PGroup
import Mathlib.GroupTheory.SemidirectProduct
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# The elementary abelian extension of a seed group
-/

namespace QLDPCEncoding

noncomputable section

variable {A C G : Type*} [Group G] (s : A → G) (P : Bits A →ₗ[Bit] Bits C)

def cayleyEdgeCodeTranslation (h : G) : cayleyEdgeCode s P ≃ₗ[Bit] cayleyEdgeCode s P where
  toFun w := ⟨cayleyEdgeLeftTranslate h w.val, cayleyEdgeCode_leftTranslate s P h w.property⟩
  invFun w := ⟨cayleyEdgeLeftTranslate h⁻¹ w.val, cayleyEdgeCode_leftTranslate s P h⁻¹ w.property⟩
  left_inv w := by
    apply Subtype.ext
    funext ⟨a, x⟩
    change w.val (a, h⁻¹ * ((h⁻¹)⁻¹ * x)) = w.val (a, x)
    simp
  right_inv w := by
    apply Subtype.ext
    funext ⟨a, x⟩
    change w.val (a, (h⁻¹)⁻¹ * (h⁻¹ * x)) = w.val (a, x)
    simp
  map_add' _ _ := Subtype.ext (map_add _ _ _)
  map_smul' _ _ := Subtype.ext (map_smul _ _ _)

private theorem cayleyEdgeCodeTranslation_one (w : cayleyEdgeCode s P) : cayleyEdgeCodeTranslation s P 1 w = w := by
  apply Subtype.ext
  funext ⟨a, x⟩
  change w.val (a, (1 : G)⁻¹ * x) = w.val (a, x)
  simp

private theorem cayleyEdgeCodeTranslation_mul (h k : G) (w : cayleyEdgeCode s P) :
    cayleyEdgeCodeTranslation s P (h * k) w = cayleyEdgeCodeTranslation s P h (cayleyEdgeCodeTranslation s P k w) := by
  apply Subtype.ext
  funext ⟨a, x⟩
  change w.val (a, (h * k)⁻¹ * x) = w.val (a, k⁻¹ * (h⁻¹ * x))
  rw [mul_inv_rev, mul_assoc]

/-- The additive dual of the edge code, written multiplicatively. -/
abbrev CayleyEdgeDual := Multiplicative (Module.Dual Bit (cayleyEdgeCode s P))

def cayleyEdgeDualAction : G →* MulAut (CayleyEdgeDual s P) where
  toFun h := (cayleyEdgeCodeTranslation s P h⁻¹).dualMap.toAddEquiv.toMultiplicative
  map_one' := by
    apply MulEquiv.ext
    intro f
    change (cayleyEdgeCodeTranslation s P (1 : G)⁻¹).dualMap (Multiplicative.toAdd f) = Multiplicative.toAdd f
    apply LinearMap.ext
    intro w
    rw [LinearEquiv.dualMap_apply, inv_one, cayleyEdgeCodeTranslation_one]
  map_mul' h k := by
    apply MulEquiv.ext
    intro f
    change (cayleyEdgeCodeTranslation s P (h * k)⁻¹).dualMap (Multiplicative.toAdd f) =
      (cayleyEdgeCodeTranslation s P h⁻¹).dualMap ((cayleyEdgeCodeTranslation s P k⁻¹).dualMap (Multiplicative.toAdd f))
    apply LinearMap.ext
    intro w
    simp only [LinearEquiv.dualMap_apply, mul_inv_rev, cayleyEdgeCodeTranslation_mul]

def cayleyEdgeEvaluation (a : A) (g : G) : CayleyEdgeDual s P :=
  Multiplicative.ofAdd ((LinearMap.proj (a, g)).comp (cayleyEdgeCode s P).subtype)

/-- Conjugates of the evaluations at the identity give the evaluations
at every labelled edge. -/
theorem cayleyEdgeDualAction_evaluation (h : G) (a : A) (g : G) :
    cayleyEdgeDualAction s P h (cayleyEdgeEvaluation s P a g) = cayleyEdgeEvaluation s P a (h * g) := by
  change (cayleyEdgeCodeTranslation s P h⁻¹).dualMap (Multiplicative.toAdd (cayleyEdgeEvaluation s P a g)) =
    Multiplicative.toAdd (cayleyEdgeEvaluation s P a (h * g))
  apply LinearMap.ext
  intro w
  change w.val (a, (h⁻¹)⁻¹ * g) = w.val (a, h * g)
  rw [inv_inv]

theorem cayleyEdgeDual_sq (e : CayleyEdgeDual s P) : e ^ 2 = 1 := by
  rw [pow_two]
  change Multiplicative.toAdd e + Multiplicative.toAdd e = 0
  exact binary_add_self _

abbrev CayleyEdgeExtension := (CayleyEdgeDual s P) ⋊[cayleyEdgeDualAction s P] G

abbrev cayleyEdgeKernel : Subgroup (CayleyEdgeExtension s P) :=
  (SemidirectProduct.rightHom : CayleyEdgeExtension s P →* G).ker

def cayleyEdgeExtension_quotient : CayleyEdgeExtension s P ⧸ cayleyEdgeKernel s P ≃* G :=
  QuotientGroup.quotientKerEquivOfSurjective _ SemidirectProduct.rightHom_surjective

theorem cayleyEdgeKernel_sq (e : cayleyEdgeKernel s P) : e ^ 2 = 1 := by
  apply Subtype.ext
  rcases e with ⟨⟨f, h⟩, he⟩
  change h = 1 at he
  subst h
  change (SemidirectProduct.inl f : CayleyEdgeExtension s P) ^ 2 = 1
  rw [← map_pow, cayleyEdgeDual_sq, map_one]

variable [Fintype A] [Fintype G]

/-- The evaluations on all labelled edges span the dual space. -/
theorem cayleyEdgeEvaluations_span :
    Submodule.span Bit (Set.range fun p : A × G => Multiplicative.toAdd (cayleyEdgeEvaluation s P p.1 p.2)) = ⊤ := by
  let S := Submodule.span Bit (Set.range fun p : A × G => Multiplicative.toAdd (cayleyEdgeEvaluation s P p.1 p.2))
  have hz : S.dualCoannihilator = ⊥ := by
    apply (Submodule.eq_bot_iff _).mpr
    intro v hv
    apply Subtype.ext
    funext p
    exact (Submodule.mem_dualCoannihilator v).mp hv _ (Submodule.subset_span ⟨p, rfl⟩)
  have h := Subspace.finrank_add_finrank_dualCoannihilator_eq S
  rw [hz, finrank_bot, add_zero, ← Subspace.dual_finrank_eq] at h
  exact Submodule.eq_top_of_finrank_eq h

theorem cayleyEdgeExtension_card : Nat.card (CayleyEdgeExtension s P) =
    2 ^ Module.finrank Bit (cayleyEdgeCode s P) * Fintype.card G := by
  rw [Nat.card_congr SemidirectProduct.equivProd, Nat.card_prod, Nat.card_eq_fintype_card (α := G)]
  have h : Nat.card (CayleyEdgeDual s P) = 2 ^ Module.finrank Bit (cayleyEdgeCode s P) := by
    change Nat.card (Module.Dual Bit (cayleyEdgeCode s P)) = _
    simpa only [Subspace.dual_finrank_eq, Nat.card_eq_fintype_card (α := Bit), ZMod.card] using
      Module.natCard_eq_pow_finrank (K := Bit) (V := Module.Dual Bit (cayleyEdgeCode s P))
  rw [h]

theorem cayleyEdgeExtension_isPGroup (hG : IsPGroup 2 G) : IsPGroup 2 (CayleyEdgeExtension s P) := by
  let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨k, hk⟩ := hG.exists_card_eq
  apply IsPGroup.of_card (n := Module.finrank Bit (cayleyEdgeCode s P) + k)
  rw [cayleyEdgeExtension_card, ← Nat.card_eq_fintype_card (α := G), hk, pow_add]

/-- Positive rate of the seed edge code gives logarithmic subgroup index
at fixed label degree. -/
theorem cayleyEdgeExtension_log_index [Fintype C] (hRate : 2 * Fintype.card C < Fintype.card A) :
    let i := Nat.card (CayleyEdgeExtension s P ⧸ cayleyEdgeKernel s P)
    i ≤ Nat.log 2 (Nat.card (CayleyEdgeExtension s P)) ∧
      Nat.log 2 (Nat.card (CayleyEdgeExtension s P)) ≤ (Fintype.card A + 1) * i := by
  let n := Nat.card (CayleyEdgeExtension s P)
  let g := Fintype.card G
  let m := Module.finrank Bit (cayleyEdgeCode s P)
  have hi : Nat.card (CayleyEdgeExtension s P ⧸ cayleyEdgeKernel s P) = g :=
    (Nat.card_congr (cayleyEdgeExtension_quotient s P).toEquiv).trans Nat.card_eq_fintype_card
  have hm : g ≤ m := by
    refine le_trans ?_ (cayleyEdgeCode_finrank_ge s P)
    simpa only [one_mul] using Nat.mul_le_mul_right g (Nat.le_sub_of_add_le (by omega : 1 + 2 * Fintype.card C ≤ Fintype.card A))
  have hm' : m ≤ Fintype.card A * g := by
    have h := Submodule.finrank_le (cayleyEdgeCode s P)
    rwa [Module.finrank_fintype_fun_eq_card, Fintype.card_prod] at h
  have hn : n = 2 ^ m * g := cayleyEdgeExtension_card s P
  have hlo : 2 ^ g ≤ n := by
    rw [hn]
    refine (Nat.pow_le_pow_right (by decide) hm).trans ?_
    exact Nat.le_mul_of_pos_right _ Fintype.card_pos
  have hhi : n ≤ 2 ^ ((Fintype.card A + 1) * g) := by
    rw [hn, Nat.add_mul, one_mul, pow_add]
    exact Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) hm') (show g < 2 ^ g from Nat.lt_two_pow_self).le
  dsimp only
  rw [hi]
  exact ⟨by simpa only [Nat.log_pow (by decide : 1 < 2)] using (Nat.log_monotone (b := 2) hlo),
    by simpa only [Nat.log_pow (by decide : 1 < 2)] using (Nat.log_monotone (b := 2) hhi)⟩

end

end QLDPCEncoding
