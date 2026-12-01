import QLDPCEncoding.BinaryCharacters
import QLDPCEncoding.WalkEnergy
import Mathlib.GroupTheory.SemidirectProduct

/-!
# A vanishing gap for the full shift

The sum of the coordinate signs is fixed by the seed steps. A single
toggle changes exactly one summand. Its Rayleigh quotient gives the
full-shift obstruction independently of the quality of the seed walk.
-/

namespace QLDPCEncoding

noncomputable section

variable {A G : Type} [Group G]

private def fullShiftTranslate (h : G) : Bits G ≃+ Bits G where
  toFun x g := x (h⁻¹ * g)
  invFun x g := x (h * g)
  left_inv x := by funext g; simp [← mul_assoc]
  right_inv x := by funext g; simp [← mul_assoc]
  map_add' _ _ := rfl

def fullShiftAction : G →* MulAut (Multiplicative (Bits G)) where
  toFun h := (fullShiftTranslate h).toMultiplicative
  map_one' := by
    ext x g
    change (Multiplicative.toAdd x) ((1 : G)⁻¹ * g) = (Multiplicative.toAdd x) g
    simp
  map_mul' h k := by
    ext x g
    change (Multiplicative.toAdd x) ((h * k)⁻¹ * g) = (Multiplicative.toAdd x) (k⁻¹ * (h⁻¹ * g))
    rw [mul_inv_rev, mul_assoc]

abbrev FullShiftExtension (G : Type) [Group G] := (Multiplicative (Bits G)) ⋊[fullShiftAction] G

variable [DecidableEq G]

def fullShiftStep (s : A → G) : Option A → Equiv.Perm (FullShiftExtension G)
  | some a => Equiv.mulRight (SemidirectProduct.inr (s a))
  | none => Equiv.mulRight (SemidirectProduct.inl (Multiplicative.ofAdd (Pi.single 1 (1 : Bit))))

private theorem fullShiftStep_some (s : A → G) (a : A) (x : Bits G) (h : G) :
    fullShiftStep s (some a) ⟨Multiplicative.ofAdd x, h⟩ = ⟨Multiplicative.ofAdd x, h * s a⟩ := by
  apply SemidirectProduct.ext
  · change Multiplicative.ofAdd x * fullShiftAction h 1 = Multiplicative.ofAdd x
    simp
  · change h * s a = h * s a
    rfl

private theorem fullShiftStep_none (s : A → G) (x : Bits G) (h : G) :
    fullShiftStep s none ⟨Multiplicative.ofAdd x, h⟩ = ⟨Multiplicative.ofAdd (x + Pi.single h 1), h⟩ := by
  apply SemidirectProduct.ext
  · change x + (fun g => (Pi.single (1 : G) (1 : Bit) : Bits G) (h⁻¹ * g)) = x + Pi.single h 1
    congr 1
    funext g
    simp [Pi.single_apply, inv_mul_eq_iff_eq_mul]
  · change h * 1 = h
    exact mul_one _

variable [Fintype A] [Fintype G]

private def shiftCoordinates : FullShiftExtension G ≃ Bits G × G :=
  SemidirectProduct.equivProd.trans (Multiplicative.toAdd.prodCongr (Equiv.refl G))

instance fullShiftExtensionFintype : Fintype (FullShiftExtension G) :=
  Fintype.ofEquiv _ shiftCoordinates.symm

private theorem fullShift_sum (f : FullShiftExtension G → ℝ) :
    ∑ w, f w = ∑ x : Bits G, ∑ h : G, f ⟨Multiplicative.ofAdd x, h⟩ := by
  have he := Equiv.sum_comp shiftCoordinates.symm f
  rw [Fintype.sum_prod_type] at he
  exact he.symm

private def coordinateSign (i : G) : AddChar (Bits G) ℝ :=
  bitSign.compAddMonoidHom (LinearMap.proj i : Bits G →ₗ[Bit] Bit).toAddMonoidHom

private theorem coordinateSign_sq (i : G) (x : Bits G) : (coordinateSign i x) ^ 2 = 1 := by
  change (bitSign (x i)) ^ 2 = 1
  by_cases h : x i = 0 <;> simp [bitSign, h]

private theorem coordinateSign_single (i j : G) : coordinateSign i (Pi.single j 1) = if i = j then -1 else 1 := by
  change bitSign ((Pi.single j (1 : Bit) : Bits G) i) = _
  by_cases h : i = j <;> simp [Pi.single_apply, bitSign, h]

private theorem sum_coordinateSign_eq_zero (i : G) : ∑ x : Bits G, coordinateSign i x = 0 := by
  classical
  have hn : coordinateSign i ≠ 0 := by
    intro h
    have he := DFunLike.congr_fun h (Pi.single i (1 : Bit))
    norm_num [coordinateSign_single, AddChar.zero_apply] at he
  simp [AddChar.sum_eq_ite, hn]

private theorem sum_coordinateSign_pair (i j : G) :
    ∑ x : Bits G, coordinateSign i x * coordinateSign j x = if i = j then (Fintype.card (Bits G) : ℝ) else 0 := by
  classical
  by_cases h : i = j
  · subst j
    simp only [← pow_two, coordinateSign_sq, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, ite_true, eq_self]
  have hn : coordinateSign i + coordinateSign j ≠ 0 := by
    intro he
    have he' := DFunLike.congr_fun he (Pi.single i (1 : Bit))
    norm_num [AddChar.add_apply, coordinateSign_single, Ne.symm h, AddChar.zero_apply] at he'
  simp only [← AddChar.add_apply, AddChar.sum_eq_ite, if_neg hn, if_neg h]

def fullShiftObservable (e : FullShiftExtension G) : ℝ := ∑ i : G, coordinateSign i (Multiplicative.toAdd e.left)

private theorem fullShiftObservable_mean_zero : ∑ e : FullShiftExtension G, fullShiftObservable e = 0 := by
  rw [fullShift_sum]
  change (∑ x : Bits G, ∑ _h : G, ∑ i : G, coordinateSign i x) = 0
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum]
  rw [Finset.sum_comm]
  simp [sum_coordinateSign_eq_zero]

private theorem fullShiftObservable_square_sum :
    sumSquares (fullShiftObservable (G := G)) = (Fintype.card G : ℝ) ^ 2 * Fintype.card (Bits G) := by
  unfold sumSquares
  rw [fullShift_sum]
  change (∑ x : Bits G, ∑ _h : G, (∑ i : G, coordinateSign i x) ^ 2) = _
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum]
  have hs : (∑ x : Bits G, (∑ i : G, coordinateSign i x) ^ 2) = (Fintype.card G : ℝ) * Fintype.card (Bits G) := by
    simp only [pow_two, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    calc
      _ = ∑ i : G, ∑ j : G, ∑ x : Bits G, coordinateSign i x * coordinateSign j x := by
        apply Finset.sum_congr rfl
        intro i _
        rw [Finset.sum_comm]
        simp only [mul_comm]
      _ = _ := by simp [sum_coordinateSign_pair, Finset.sum_ite_eq, nsmul_eq_mul]
  rw [hs]
  ring

private theorem fullShiftObservable_diff (s : A → G) (x : Bits G) (h : G) :
    fullShiftObservable (fullShiftStep s none ⟨Multiplicative.ofAdd x, h⟩) -
      fullShiftObservable ⟨Multiplicative.ofAdd x, h⟩ = -2 * coordinateSign h x := by
  rw [fullShiftStep_none]
  change (∑ i : G, coordinateSign i (x + Pi.single h 1)) - (∑ i : G, coordinateSign i x) = _
  rw [← Finset.sum_sub_distrib, Finset.sum_eq_single h]
  · rw [AddChar.map_add_eq_mul, coordinateSign_single, if_pos rfl]
    ring
  · intro i _ hi
    rw [AddChar.map_add_eq_mul, coordinateSign_single, if_neg hi, mul_one, sub_self]
  · simp

private theorem meanSquareDisplacement_fullShift (s : A → G) :
    meanSquareDisplacement (fullShiftStep s) (fullShiftObservable (G := G)) =
      4 * (Fintype.card G : ℝ) * Fintype.card (Bits G) / (Fintype.card A + 1) := by
  have hSeed (a : A) : squareDisplacement (fullShiftStep s (some a)) fullShiftObservable = 0 := by
    unfold squareDisplacement sumSquares
    rw [fullShift_sum]
    simp only [fullShiftStep_some, fullShiftObservable, sub_self, zero_pow (by decide : (2 : ℕ) ≠ 0), Finset.sum_const_zero]
  have hToggle : squareDisplacement (fullShiftStep s none) fullShiftObservable =
      4 * (Fintype.card G : ℝ) * Fintype.card (Bits G) := by
    unfold squareDisplacement sumSquares
    rw [fullShift_sum]
    simp only [fullShiftObservable_diff, mul_pow, coordinateSign_sq, mul_one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    ring
  rw [meanSquareDisplacement, Fintype.sum_option, Fintype.card_option]
  simp only [hSeed, hToggle, Finset.sum_const_zero, add_zero, Nat.cast_succ]

/-- The lifts of the seed steps and one toggle have the stated upper
bound on the gap. Increasing the seed size makes this bound vanish at
fixed degree. -/
theorem fullShift_gap_le (s : A → G) {lam : ℝ} (hlam : 0 ≤ lam) (h : WalkNormBound (fullShiftStep s) lam) :
    1 - lam ≤ 2 / ((Fintype.card G : ℝ) * (Fintype.card A + 1)) := by
  let f := fullShiftObservable (G := G)
  have hc : centered f = f := by funext x; simp [centered, f, fullShiftObservable_mean_zero]
  have he := centered_le_displacement (fullShiftStep s) hlam h f
  rw [hc, fullShiftObservable_square_sum, meanSquareDisplacement_fullShift] at he
  have hG : 0 < (Fintype.card G : ℝ) := by exact_mod_cast Fintype.card_pos
  have hB : 0 < (Fintype.card (Bits G) : ℝ) := by exact_mod_cast Fintype.card_pos
  have hA : 0 < (Fintype.card A : ℝ) + 1 := by positivity
  have he' := (le_div_iff₀ hA).mp he
  apply (le_div_iff₀ (mul_pos hG hA)).mpr
  have he'' : (1 - lam) * ((Fintype.card G : ℝ) * (Fintype.card A + 1)) *
      (2 * (Fintype.card G : ℝ) * Fintype.card (Bits G)) ≤ 2 * (2 * (Fintype.card G : ℝ) * Fintype.card (Bits G)) := by
    calc
      _ = (2 * (1 - lam) * ((Fintype.card G : ℝ) ^ 2 * Fintype.card (Bits G))) * (Fintype.card A + 1) := by ring
      _ ≤ 4 * (Fintype.card G : ℝ) * Fintype.card (Bits G) := he'
      _ = _ := by ring
  exact le_of_mul_le_mul_right he'' (by positivity)

end

end QLDPCEncoding
