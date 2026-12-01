import QLDPCEncoding.WalkMixing
import QLDPCEncoding.Algebra
import QEC.Coding.Core.Definitions
import Mathlib.LinearAlgebra.Dimension.RankNullity

/-!
# The edge code used in the elementary extension

The address and label identify an edge in the bipartite Cayley graph.
Both vertex classes use the same local check. Left translation preserves
all constraints even when several labels carry the same group element.
-/

namespace QLDPCEncoding

open QEC.Coding

noncomputable section

variable {A C G : Type*} [Group G]

def cayleyEdgeLocal (s : A → G) (side : Bool) (g : G) : Bits (A × G) →ₗ[Bit] Bits A where
  toFun z a := z (a, if side then g * (s a)⁻¹ else g)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def cayleyEdgeChecks (s : A → G) (P : Bits A →ₗ[Bit] Bits C) : Bits (A × G) →ₗ[Bit] Bits (Bool × C × G) :=
  LinearMap.pi fun k => (LinearMap.proj k.2.1).comp (P.comp (cayleyEdgeLocal s k.1 k.2.2))

def cayleyEdgeCode (s : A → G) (P : Bits A →ₗ[Bit] Bits C) : Submodule Bit (Bits (A × G)) :=
  LinearMap.ker (cayleyEdgeChecks s P)

theorem mem_cayleyEdgeCode (s : A → G) (P : Bits A →ₗ[Bit] Bits C) (z : Bits (A × G)) :
    z ∈ cayleyEdgeCode s P ↔ ∀ b g, P (cayleyEdgeLocal s b g z) = 0 := by
  rw [cayleyEdgeCode, LinearMap.mem_ker]
  constructor
  · intro h b g
    funext c
    exact congrFun h (b, c, g)
  · intro h
    funext ⟨b, c, g⟩
    exact congrFun (h b g) c

def cayleyEdgeLeftTranslate (h : G) : Bits (A × G) ≃ₗ[Bit] Bits (A × G) :=
  LinearEquiv.funCongrLeft Bit Bit ((Equiv.refl A).prodCongr (Equiv.mulLeft h⁻¹))

theorem cayleyEdgeLocal_leftTranslate (s : A → G) (h g : G) (b : Bool) (z : Bits (A × G)) :
    cayleyEdgeLocal s b g (cayleyEdgeLeftTranslate h z) = cayleyEdgeLocal s b (h⁻¹ * g) z := by
  funext a
  cases b with
  | false => rfl
  | true =>
    change z (a, h⁻¹ * (g * (s a)⁻¹)) = z (a, h⁻¹ * g * (s a)⁻¹)
    rw [mul_assoc]

theorem cayleyEdgeCode_leftTranslate (s : A → G) (P : Bits A →ₗ[Bit] Bits C) (h : G)
    {z : Bits (A × G)} (hz : z ∈ cayleyEdgeCode s P) :
    cayleyEdgeLeftTranslate h z ∈ cayleyEdgeCode s P := by
  apply (mem_cayleyEdgeCode s P _).mpr
  intro b g
  rw [cayleyEdgeLocal_leftTranslate]
  exact (mem_cayleyEdgeCode s P z).mp hz b (h⁻¹ * g)

variable [Fintype A] [Fintype G]

/-- There are at most two local check lists per group address. -/
theorem cayleyEdgeCode_finrank_ge [Fintype C] (s : A → G) (P : Bits A →ₗ[Bit] Bits C) :
    (Fintype.card A - 2 * Fintype.card C) * Fintype.card G ≤ Module.finrank Bit (cayleyEdgeCode s P) := by
  have h := (cayleyEdgeChecks s P).finrank_range_add_finrank_ker
  have hr := Submodule.finrank_le (LinearMap.range (cayleyEdgeChecks s P))
  rw [Module.finrank_fintype_fun_eq_card, Fintype.card_prod] at h
  rw [Module.finrank_fintype_fun_eq_card, Fintype.card_prod, Fintype.card_prod, Fintype.card_bool, ← Nat.mul_assoc] at hr
  change _ + Module.finrank Bit (cayleyEdgeCode s P) = _ at h
  rw [Nat.sub_mul]
  omega

private theorem sum_local_edgeWeight (s : A → G) (b : Bool) (z : Bits (A × G)) :
    ∑ g, HammingWeight (cayleyEdgeLocal s b g z) = HammingWeight z := by
  simp only [HammingWeight, hammingSupport, Finset.card_filter, Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  cases b with
  | false => rfl
  | true => exact Equiv.sum_comp (Equiv.mulRight ((s a)⁻¹)) (fun g => if z (a, g) ≠ 0 then 1 else 0)

variable [Nonempty A]

/-- Mixing gives the distance bound from a local weight condition at
both ends of every edge. The two local codes can differ. -/
theorem cayleyEdgeWord_distance (s : A → G) {δ lam : ℝ}
    (hδ : 0 < δ) (hlam : 0 ≤ lam) (hwalk : WalkNormBound (fun a => Equiv.mulRight (s a)) lam)
    (z : Bits (A × G))
    (hlocal : ∀ b g, cayleyEdgeLocal s b g z ≠ 0 → δ * Fintype.card A ≤ (HammingWeight (cayleyEdgeLocal s b g z) : ℝ))
    (hne : z ≠ 0) :
    δ * (δ - lam) * Fintype.card A * Fintype.card G ≤ (HammingWeight z : ℝ) := by
  classical
  let D : ℝ := Fintype.card A
  let g : ℝ := Fintype.card G
  let w : ℝ := HammingWeight z
  let q := δ * D
  let N := w / q
  let active (b : Bool) (x : G) : ℝ := if cayleyEdgeLocal s b x z = 0 then 0 else 1
  have hD : 0 < D := by dsimp only [D]; exact_mod_cast Fintype.card_pos
  have hg : 0 < g := by dsimp only [g]; exact_mod_cast Fintype.card_pos
  have hq : 0 < q := mul_pos hδ hD
  have hw : 0 < w := by
    dsimp only [w]
    exact_mod_cast Nat.pos_of_ne_zero (fun h => hne ((HammingWeight_eq_zero_iff z).mp h))
  have hsum (b : Bool) : ∑ x, active b x ≤ N := by
    apply (le_div_iff₀ hq).mpr
    change (∑ x, active b x) * q ≤ (HammingWeight z : ℝ)
    rw [mul_comm _ q, Finset.mul_sum, ← sum_local_edgeWeight s b z, Nat.cast_sum]
    apply Finset.sum_le_sum
    intro x _
    by_cases h : cayleyEdgeLocal s b x z = 0
    · simp [active, h]
    · simpa only [active, if_neg h, mul_one] using hlocal b x h
  have hind (b : Bool) (x : G) : active b x = 0 ∨ active b x = 1 := by
    by_cases h : cayleyEdgeLocal s b x z = 0 <;> simp [active, h]
  have hcount : w ≤ ∑ x, active false x * ∑ a : A, active true (x * s a) := by
    simp only [w, HammingWeight, hammingSupport, Finset.card_filter, Nat.cast_sum, Fintype.sum_prod_type,
      Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_le_sum
    intro x _
    apply Finset.sum_le_sum
    intro a _
    by_cases h : z (a, x) = 0
    · rcases hind false x with he | he <;> rcases hind true (x * s a) with he' | he' <;> simp [h, he, he']
    · have hl : cayleyEdgeLocal s false x z ≠ 0 := fun he => h (congrFun he a)
      have hr : cayleyEdgeLocal s true (x * s a) z ≠ 0 := fun he => h (by
        have ha := congrFun he a
        change z (a, x * s a * (s a)⁻¹) = 0 at ha
        simpa only [mul_inv_cancel_right] using ha)
      simp [h, active, hl, hr]
  have hm := indicator_walk_bound (fun a => Equiv.mulRight (s a)) hlam hwalk (active false) (active true)
    (hind false) (hind true) (hsum false) (hsum true)
  have hDN : 0 ≤ D * (N / g + lam) := by dsimp only [N]; positivity
  have havg : ((∑ x, active false x) + ∑ x, active true x) / 2 ≤ N := by
    linarith only [hsum false, hsum true]
  have hbound : w ≤ D * (N / g + lam) * N := by
    calc
      _ ≤ D * (N / g + lam) * ((∑ x, active false x) + ∑ x, active true x) / 2 := hcount.trans hm
      _ ≤ _ := by rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_left havg hDN
  have hb : q ≤ D * (N / g + lam) := by
    have h := (le_div_iff₀ hq).mp (show w ≤ (D * (N / g + lam) * w) / q by
      rw [mul_div_assoc]; exact hbound)
    exact (mul_le_mul_iff_right₀ hw).mp (by rwa [mul_comm w (D * (N / g + lam))])
  have hδ' : δ ≤ N / g + lam := by
    change δ * D ≤ D * (N / g + lam) at hb
    exact (mul_le_mul_iff_left₀ hD).mp (by rwa [mul_comm (N / g + lam) D])
  have hN : (δ - lam) * g ≤ N := (le_div_iff₀ hg).mp (sub_le_iff_le_add.mpr hδ')
  calc
    _ = (δ - lam) * g * q := by dsimp only [D, g, q]; ring
    _ ≤ w := (le_div_iff₀ hq).mp hN

/-- The seed edge code has the same local check at both endpoints. -/
theorem cayleyEdgeCode_distance (s : A → G) (P : Bits A →ₗ[Bit] Bits C) {δ lam : ℝ}
    (hδ : 0 < δ) (hlam : 0 ≤ lam) (hwalk : WalkNormBound (fun a => Equiv.mulRight (s a)) lam)
    (hlocal : ∀ x : Bits A, P x = 0 → x ≠ 0 → δ * Fintype.card A ≤ (HammingWeight x : ℝ))
    (z : Bits (A × G)) (hz : z ∈ cayleyEdgeCode s P) (hne : z ≠ 0) :
    δ * (δ - lam) * Fintype.card A * Fintype.card G ≤ (HammingWeight z : ℝ) :=
  cayleyEdgeWord_distance s hδ hlam hwalk z (fun b g h => hlocal _ ((mem_cayleyEdgeCode s P z).mp hz b g) h) hne

end

end QLDPCEncoding
