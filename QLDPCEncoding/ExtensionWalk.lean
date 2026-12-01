import QLDPCEncoding.BinaryCharacters
import QLDPCEncoding.ElementaryExtension
import QLDPCEncoding.WalkEnergy

/-!
# A uniform gap on the elementary extension

The seed steps bound the distance from functions constant on seed
fibres. On those functions, the evaluation steps see all translates of
each edge coordinate and their energy is controlled by the code distance.
-/

namespace QLDPCEncoding

open QEC.Coding

noncomputable section

variable {A C G : Type*} [Group G] (s : A → G) (P : Bits A →ₗ[Bit] Bits C)

def cayleyExtensionSeedStep (a : A) : Equiv.Perm (CayleyEdgeExtension s P) :=
  Equiv.mulRight (SemidirectProduct.inr (s a))

def cayleyExtensionToggleStep (a : A) : Equiv.Perm (CayleyEdgeExtension s P) :=
  Equiv.mulRight (SemidirectProduct.inl (cayleyEdgeEvaluation s P a 1))

def cayleyExtensionStep (k : Bool × A) : Equiv.Perm (CayleyEdgeExtension s P) :=
  if k.1 then cayleyExtensionToggleStep s P k.2 else cayleyExtensionSeedStep s P k.2

def cayleyExtensionLazyGenerator (k : Bool × Bool × A) : CayleyEdgeExtension s P :=
  if k.1 then
    if k.2.1 then SemidirectProduct.inl (cayleyEdgeEvaluation s P k.2.2 1) else SemidirectProduct.inr (s k.2.2)
  else 1

def cayleyExtensionInverseLabels (r : Equiv.Perm A) : Equiv.Perm (Bool × Bool × A) where
  toFun p := (p.1, p.2.1, if p.2.1 then p.2.2 else r p.2.2)
  invFun p := (p.1, p.2.1, if p.2.1 then p.2.2 else r.symm p.2.2)
  left_inv := by rintro ⟨b, c, a⟩; cases c <;> simp
  right_inv := by rintro ⟨b, c, a⟩; cases c <;> simp

theorem cayleyExtensionLazyGenerator_inverse (r : Equiv.Perm A) (h : ∀ a, s (r a) = (s a)⁻¹) (i : Bool × Bool × A) :
    cayleyExtensionLazyGenerator s P (cayleyExtensionInverseLabels r i) = (cayleyExtensionLazyGenerator s P i)⁻¹ := by
  have he (a : A) : (cayleyEdgeEvaluation s P a 1)⁻¹ = cayleyEdgeEvaluation s P a 1 := by
    have hs := cayleyEdgeDual_sq s P (cayleyEdgeEvaluation s P a 1)
    rw [pow_two] at hs
    exact (mul_eq_one_iff_eq_inv.mp hs).symm
  rcases i with ⟨b, c, a⟩
  cases b <;> cases c <;> simp [cayleyExtensionLazyGenerator, cayleyExtensionInverseLabels, h, he]
  rw [← map_inv, he]

theorem cayleyExtensionLazyGenerator_walk :
    (fun i => Equiv.mulRight (cayleyExtensionLazyGenerator s P i)) = lazyWalkSteps (cayleyExtensionStep s P) := by
  funext ⟨b, c, a⟩
  cases b
  · apply Equiv.ext
    intro g
    change g * (1 : CayleyEdgeExtension s P) = g
    exact mul_one _
  · cases c <;> rfl

variable [Fintype A] [Fintype G]

local instance : Fintype (cayleyEdgeCode s P) := Fintype.ofFinite _

local instance : Fintype (Module.Dual Bit (cayleyEdgeCode s P)) :=
  @Fintype.ofFinite _ (Finite.of_injective (fun f : Module.Dual Bit (cayleyEdgeCode s P) =>
    (f : cayleyEdgeCode s P → Bit)) DFunLike.coe_injective)

private def cayleyExtensionCoordinates : CayleyEdgeExtension s P ≃ Module.Dual Bit (cayleyEdgeCode s P) × G :=
  SemidirectProduct.equivProd.trans (Multiplicative.toAdd.prodCongr (Equiv.refl G))

@[instance_reducible] def cayleyEdgeExtensionFintype : Fintype (CayleyEdgeExtension s P) :=
  Fintype.ofEquiv _ (cayleyExtensionCoordinates s P).symm

attribute [local instance] cayleyEdgeExtensionFintype

local notation "Ext" => CayleyEdgeExtension s P
local notation "Dual" => Module.Dual Bit (cayleyEdgeCode s P)

private theorem sum_cayleyExtension (f : Ext → ℝ) :
    ∑ x, f x = ∑ e : Dual, ∑ h : G, f ⟨Multiplicative.ofAdd e, h⟩ := by
  have hs := Equiv.sum_comp (cayleyExtensionCoordinates s P).symm f
  rw [Fintype.sum_prod_type] at hs
  exact hs.symm

omit [Fintype A] [Fintype G] in
private theorem cayleyExtensionSeedStep_apply (a : A) (e : CayleyEdgeDual s P) (h : G) :
    cayleyExtensionSeedStep s P a ⟨e, h⟩ = ⟨e, h * s a⟩ := by
  change (⟨e, h⟩ : Ext) * SemidirectProduct.inr (s a) = _
  apply SemidirectProduct.ext
  · simp
  · rfl

omit [Fintype A] [Fintype G] in
private theorem cayleyExtensionToggleStep_apply (a : A) (e : CayleyEdgeDual s P) (h : G) :
    cayleyExtensionToggleStep s P a ⟨e, h⟩ = ⟨e * cayleyEdgeEvaluation s P a h, h⟩ := by
  change (⟨e, h⟩ : Ext) * SemidirectProduct.inl (cayleyEdgeEvaluation s P a 1) = _
  apply SemidirectProduct.ext
  · simp [cayleyEdgeDualAction_evaluation]
  · simp

private def seedMean (f : Ext → ℝ) (e : Dual) : ℝ :=
  (∑ h : G, f ⟨Multiplicative.ofAdd e, h⟩) / Fintype.card G

private def seedProjection (f : Ext → ℝ) (x : Ext) : ℝ :=
  seedMean s P f (Multiplicative.toAdd x.left)

private theorem seedMean_sum_zero (f : Ext → ℝ) (hf : ∑ x, f x = 0) : ∑ e, seedMean s P f e = 0 := by
  simp only [seedMean, ← Finset.sum_div, ← sum_cayleyExtension, hf, zero_div]

variable [Nonempty A]

private theorem seedProjection_error_le {lam : ℝ} (hlam : 0 ≤ lam)
    (hwalk : WalkNormBound (fun a => Equiv.mulRight (s a)) lam) (f : Ext → ℝ) :
    2 * (1 - lam) * sumSquares (f - seedProjection s P f) ≤
      meanSquareDisplacement (cayleyExtensionSeedStep s P) f := by
  have hsum : meanSquareDisplacement (cayleyExtensionSeedStep s P) f =
      ∑ e : Dual, meanSquareDisplacement (fun a => Equiv.mulRight (s a)) (fun h : G => f ⟨Multiplicative.ofAdd e, h⟩) := by
    simp only [meanSquareDisplacement, squareDisplacement, sumSquares, sum_cayleyExtension,
      cayleyExtensionSeedStep_apply, ← Finset.sum_div]
    rw [Finset.sum_comm]
    rfl
  rw [hsum]
  simp only [sumSquares, sum_cayleyExtension, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro e _
  rw [← Finset.mul_sum]
  exact centered_le_displacement (fun a => Equiv.mulRight (s a)) hlam hwalk (fun h : G => f ⟨Multiplicative.ofAdd e, h⟩)

private theorem seedProjection_toggle_energy (f : Ext → ℝ) (hf : ∑ x, f x = 0) (δ : ℝ)
    (hd : ∀ v : cayleyEdgeCode s P, v ≠ 0 → δ * Fintype.card (A × G) ≤ (HammingWeight v.val : ℝ)) :
    4 * δ * sumSquares (seedProjection s P f) ≤ meanSquareDisplacement (cayleyExtensionToggleStep s P) (seedProjection s P f) := by
  let T (p : A × G) := Multiplicative.toAdd (cayleyEdgeEvaluation s P p.1 p.2)
  let u := seedMean s P f
  let g : ℝ := Fintype.card G
  have hg : 0 < g := by dsimp only [g]; exact_mod_cast Fintype.card_pos
  have hA : (Fintype.card A : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hd' (v : cayleyEdgeCode s P) (hv : v ≠ 0) :
      δ * Fintype.card (A × G) ≤ (HammingWeight (fun p => T p v) : ℝ) := hd v hv
  have hR := binaryEvaluationWalk_rayleigh_le T δ hd' u (seedMean_sum_zero s P f hf)
  have henergy : 4 * δ * sumSquares u ≤ meanSquareDisplacement (fun p => Equiv.addRight (T p)) u := by
    rw [meanSquareDisplacement_eq]
    linarith only [hR]
  have hnorm : sumSquares (seedProjection s P f) = g * sumSquares u := by
    rw [sumSquares, sum_cayleyExtension]
    change (∑ e : Dual, ∑ _h : G, (u e) ^ 2) = _
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum, sumSquares, g]
  have hdisp : meanSquareDisplacement (cayleyExtensionToggleStep s P) (seedProjection s P f) =
      g * meanSquareDisplacement (fun p => Equiv.addRight (T p)) u := by
    simp only [meanSquareDisplacement, squareDisplacement, sumSquares, sum_cayleyExtension,
      cayleyExtensionToggleStep_apply, Fintype.sum_prod_type, Fintype.card_prod, Nat.cast_mul]
    change (∑ a : A, ∑ e : Dual, ∑ h : G, (u (e + T (a, h)) - u e) ^ 2) / Fintype.card A =
      g * ((∑ a : A, ∑ h : G, ∑ e : Dual, (u (e + T (a, h)) - u e) ^ 2) / (Fintype.card A * g))
    have he (a : A) : (∑ e : Dual, ∑ h : G, (u (e + T (a, h)) - u e) ^ 2) =
        ∑ h : G, ∑ e : Dual, (u (e + T (a, h)) - u e) ^ 2 := Finset.sum_comm
    simp_rw [he]
    field_simp
  rw [hnorm, hdisp, mul_left_comm]
  exact mul_le_mul_of_nonneg_left henergy hg.le

omit [Nonempty A] in
private theorem extension_energy_split (f : Ext → ℝ) :
    meanSquareDisplacement (cayleyExtensionStep s P) f =
      (meanSquareDisplacement (cayleyExtensionSeedStep s P) f +
        meanSquareDisplacement (cayleyExtensionToggleStep s P) f) / 2 := by
  simp only [meanSquareDisplacement, cayleyExtensionStep, Fintype.sum_prod_type, Fintype.sum_bool,
    Fintype.card_prod, Fintype.card_bool, Bool.false_eq_true, if_false, ite_true,
    ← add_div, div_div, Nat.cast_mul, Nat.cast_ofNat, mul_comm (2 : ℝ)]
  ring

def cayleyExtensionGap (δ lam : ℝ) : ℝ := 2 * (1 - lam) * δ / (4 * (6 + 2 * δ))

theorem cayleyExtensionGap_pos {δ lam : ℝ} (hδ : 0 < δ) (hlam : lam < 1) : 0 < cayleyExtensionGap δ lam := by
  unfold cayleyExtensionGap
  exact div_pos (mul_pos (mul_pos (by norm_num) (sub_pos.mpr hlam)) hδ) (by positivity)

theorem cayleyExtensionGap_le_one {δ lam : ℝ} (hδ : 0 ≤ δ) (hlam : 0 ≤ lam) : cayleyExtensionGap δ lam ≤ 1 := by
  unfold cayleyExtensionGap
  apply (div_le_iff₀ (by positivity : 0 < 4 * (6 + 2 * δ))).mpr
  nlinarith only [hδ, mul_nonneg hδ hlam]

def cayleyExtensionNorm (δ lam : ℝ) : ℝ := Real.sqrt ((1 + (1 - cayleyExtensionGap δ lam)) / 2)

theorem cayleyExtensionNorm_nonneg (δ lam : ℝ) : 0 ≤ cayleyExtensionNorm δ lam := Real.sqrt_nonneg _

theorem cayleyExtensionNorm_lt_one {δ lam : ℝ} (hδ : 0 < δ) (hlam : lam < 1) : cayleyExtensionNorm δ lam < 1 := by
  apply (Real.sqrt_lt' (by norm_num : (0 : ℝ) < 1)).mpr
  linarith [cayleyExtensionGap_pos hδ hlam]

/-- The seed walk and its edge-evaluation extension have a uniform
Rayleigh gap determined by the seed norm and edge-code distance. -/
theorem cayleyExtension_rayleigh_le {lam δ : ℝ} (hlam : 0 ≤ lam) (hlam' : lam < 1) (hδ : 0 < δ)
    (hwalk : WalkNormBound (fun a => Equiv.mulRight (s a)) lam)
    (hd : ∀ v : cayleyEdgeCode s P, v ≠ 0 → δ * Fintype.card (A × G) ≤ (HammingWeight v.val : ℝ))
    (f : Ext → ℝ) (hf : ∑ x, f x = 0) :
    ∑ x, f x * walkAverage (cayleyExtensionStep s P) f x ≤ (1 - cayleyExtensionGap δ lam) * sumSquares f := by
  let u := seedProjection s P f
  let v := f - u
  let S := sumSquares v
  let U := sumSquares u
  let F := sumSquares f
  let a := 2 * (1 - lam)
  let B := 6 + 2 * δ
  let E₁ := meanSquareDisplacement (cayleyExtensionSeedStep s P) f
  let E₂ := meanSquareDisplacement (cayleyExtensionToggleStep s P) f
  have ha : 0 < a := mul_pos (by norm_num) (sub_pos.mpr hlam')
  have hB : 0 < B := by dsimp only [B]; positivity
  have hE₁ : 0 ≤ E₁ := meanSquareDisplacement_nonneg _ _
  have hE₂ : 0 ≤ E₂ := meanSquareDisplacement_nonneg _ _
  have hs : a * S ≤ E₁ := seedProjection_error_le s P hlam hwalk f
  have hd₀ : 4 * δ * U ≤ meanSquareDisplacement (cayleyExtensionToggleStep s P) u := seedProjection_toggle_energy s P f hf δ hd
  have hadd : f + -v = u := by
    funext x
    change f x + -(f x - u x) = u x
    ring
  have hS : sumSquares (-v) = S := by simp only [sumSquares, Pi.neg_apply, neg_sq, S]
  have htriangle := meanSquareDisplacement_add_le (cayleyExtensionToggleStep s P) f (-v)
  rw [hadd] at htriangle
  have hv := meanSquareDisplacement_le_four (cayleyExtensionToggleStep s P) (-v)
  rw [hS] at hv
  have hd' : 4 * δ * U ≤ 2 * E₂ + 8 * S := by
    change meanSquareDisplacement (cayleyExtensionToggleStep s P) u ≤
      2 * (E₂ + meanSquareDisplacement (cayleyExtensionToggleStep s P) (-v)) at htriangle
    linarith only [hd₀, htriangle, hv]
  have hF : F ≤ 2 * U + 2 * S := by
    simp only [F, U, S, sumSquares, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro x _
    change f x ^ 2 ≤ 2 * u x ^ 2 + 2 * (f x - u x) ^ 2
    nlinarith only [sq_nonneg (f x - 2 * u x)]
  have hδF : δ * F ≤ E₂ + (4 + 2 * δ) * S := by
    have h := mul_le_mul_of_nonneg_left hF hδ.le
    linarith only [h, hd']
  have haggregate : a * δ * F ≤ B * (E₁ + E₂) := by
    calc
      _ = a * (δ * F) := mul_assoc _ _ _
      _ ≤ a * (E₂ + (4 + 2 * δ) * S) := mul_le_mul_of_nonneg_left hδF ha.le
      _ = (4 + 2 * δ) * (a * S) + a * E₂ := by ring
      _ ≤ B * E₁ + B * E₂ := add_le_add
        ((mul_le_mul_of_nonneg_left hs (by positivity)).trans (mul_le_mul_of_nonneg_right (by dsimp only [B]; linarith) hE₁))
        (mul_le_mul_of_nonneg_right (by dsimp only [a, B]; linarith) hE₂)
      _ = _ := (mul_add _ _ _).symm
  let pairing := ∑ x, f x * walkAverage (cayleyExtensionStep s P) f x
  have he : (E₁ + E₂) / 2 = 2 * (F - pairing) :=
    (extension_energy_split s P f).symm.trans (meanSquareDisplacement_eq _ _)
  have hdivide : (a * δ * F) / (4 * B) ≤ F - pairing := by
    apply (div_le_iff₀ (by positivity : 0 < 4 * B)).mpr
    have hw : E₁ + E₂ = 4 * (F - pairing) := by linarith only [he]
    rw [hw] at haggregate
    calc
      _ ≤ B * (4 * (F - pairing)) := haggregate
      _ = _ := by ring
  change pairing ≤ (1 - (a * δ) / (4 * B)) * F
  rw [← div_mul_eq_mul_div] at hdivide
  rw [sub_mul, one_mul]
  linarith only [hdivide]

/-- The lazified walk on the extension has nonconstant norm below one. -/
theorem cayleyExtension_lazy_norm {lam δ : ℝ} (hlam : 0 ≤ lam) (hlam' : lam < 1) (hδ : 0 < δ)
    (hwalk : WalkNormBound (fun a => Equiv.mulRight (s a)) lam)
    (hd : ∀ v : cayleyEdgeCode s P, v ≠ 0 → δ * Fintype.card (A × G) ≤ (HammingWeight v.val : ℝ)) :
    WalkNormBound (lazyWalkSteps (cayleyExtensionStep s P)) (cayleyExtensionNorm δ lam) :=
  lazyWalkSteps_norm _ (by linarith [cayleyExtensionGap_le_one hδ.le hlam]) (cayleyExtension_rayleigh_le s P hlam hlam' hδ hwalk hd)

end

end QLDPCEncoding
