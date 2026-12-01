import QLDPCEncoding.CongruenceLayer

/-!
# Squares on successive congruence layers

The next digit of a square is the current digit at every layer
after the first. At the first layer the next digit is `X + X²`.
-/

namespace QLDPCEncoding.CongruenceSeed

open Matrix

variable {I : Type*} [Fintype I] [DecidableEq I]

private theorem liftLayerBit_reduce_eq_mul (s : ℕ) (x : Coeff (s + 1)) :
    liftLayerBit s (reduce (s + 1) x) = filtrationScalar (s + 1) s * x := by
  let a := filtrationScalar (s + 1) s
  have htwo : a * 2 = 0 := by
    change ((2 ^ (s + 1) : ℕ) : Coeff (s + 1)) * 2 = 0
    have hz := ZMod.natCast_self (2 ^ (s + 1 + 1))
    change ((2 ^ (s + 1) * 2 : ℕ) : Coeff (s + 1)) = 0 at hz
    simpa only [Nat.cast_mul, Nat.cast_two] using hz
  let k := x.val
  have hx : (k : Coeff (s + 1)) = x := ZMod.natCast_zmod_val x
  rw [← hx, map_natCast]
  change ((2 ^ (s + 1) * (k : ZMod 2).val : ℕ) : Coeff (s + 1)) = a * (k : Coeff (s + 1))
  rw [ZMod.val_natCast, Nat.cast_mul]
  have hk : (((k % 2 : ℕ) : Coeff (s + 1))) + 2 * ((k / 2 : ℕ) : Coeff (s + 1)) = k := by
    simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_two] using
      congrArg (fun n : ℕ => (n : Coeff (s + 1))) (Nat.mod_add_div k 2)
  change a * ((k % 2 : ℕ) : Coeff (s + 1)) = a * (k : Coeff (s + 1))
  conv_rhs => rw [← hk]
  rw [mul_add, ← mul_assoc a 2, htwo, zero_mul, add_zero]

/-- Read the first binary digit of a filtration element. -/
noncomputable def filtrationDigitHom (t s : ℕ) (h : s < t) :
    filtration I t s →* Multiplicative (TraceZero I) :=
  (traceZeroLayerEquiv I s).symm.toMonoidHom.comp (filtrationStepMap t s h)

noncomputable def filtrationDigit (t s : ℕ) (h : s < t) (g : filtration I t s) : TraceZero I :=
  (filtrationDigitHom t s h g).toAdd

theorem filtrationDigit_eq_zero_iff (t s : ℕ) (h : s < t) (g : filtration I t s) :
    filtrationDigit t s h g = 0 ↔ g.1 ∈ filtration I t (s + 1) := by
  rw [← filtrationStepMap_ker t s h g]
  change (traceZeroLayerEquiv I s).symm (filtrationStepMap t s h g) = 1 ↔ filtrationStepMap t s h g = 1
  exact ⟨fun hg => (traceZeroLayerEquiv I s).symm.injective (hg.trans (map_one _).symm),
    fun hg => (congrArg (traceZeroLayerEquiv I s).symm hg).trans (map_one _)⟩

theorem filtrationDigit_eq_reduction (t s : ℕ) (h : s < t) (g : filtration I t s)
    (X : Matrix I I (Coeff t)) (hX : g.1.1.1 = 1 + filtrationScalar t s • X) :
    (filtrationDigit t s h g).1 = (reduce t).mapMatrix X := by
  let r := reduceLevel (s + 1) t h
  have hscaled : r.mapMatrix g.1.1.1 = 1 + scaledBitMatrix s ((reduce t).mapMatrix X) := by
    rw [hX, map_add, map_one]
    apply congrArg ((1 : Matrix I I (Coeff (s + 1))) + ·)
    apply Matrix.ext
    intro i j
    change r (filtrationScalar t s * X i j) = liftLayerBit s (reduce t (X i j))
    rw [map_mul, ← reduce_reduceLevel (s + 1) t h (X i j), liftLayerBit_reduce_eq_mul]
    change r ((2 ^ (s + 1) : ℕ) : Coeff t) * r (X i j) =
      ((2 ^ (s + 1) : ℕ) : Coeff (s + 1)) * r (X i j)
    rw [map_natCast]
  have he := (traceZeroLayerEquiv I s).apply_symm_apply (filtrationStepMap t s h g)
  have hm := congrArg (fun z : Layer I s => z.1.1.1) he
  change 1 + scaledBitMatrix s (filtrationDigit t s h g).1 = r.mapMatrix g.1.1.1 at hm
  rw [hscaled] at hm
  have hd := add_left_cancel hm
  apply Matrix.ext
  intro i j
  exact liftLayerBit_injective s (congr_fun (congr_fun hd i) j)

theorem filtrationDigit_surjective [Nonempty I] (t s : ℕ) (h : s < t) :
    Function.Surjective (filtrationDigit (I := I) t s h) := by
  intro X
  obtain ⟨g, hg⟩ := filtrationStepMap_surjective (I := I) t s h
    (traceZeroLayerEquiv I s (Multiplicative.ofAdd X))
  refine ⟨g, ?_⟩
  change ((traceZeroLayerEquiv I s).symm (filtrationStepMap t s h g)).toAdd = X
  rw [hg, MulEquiv.symm_apply_apply]
  rfl

/-- Square a filtration element and regard it in the next subgroup. -/
def filtrationSquare {t s : ℕ} (g : filtration I t s) : filtration I t (s + 1) :=
  ⟨g.1 ^ 2, square_mem_filtration s g.2⟩

/-- The exact binary matrix produced by squaring on a successive layer. -/
theorem filtrationDigit_square (t s : ℕ) (h : s + 1 < t) (g : filtration I t s) :
    let X := (filtrationDigit t s ((Nat.lt_succ_self s).trans h) g).1
    (filtrationDigit t (s + 1) h (filtrationSquare g)).1 = if s = 0 then X + X * X else X := by
  obtain ⟨X, hX⟩ := (mem_filtration_iff s g.1).mp g.2
  have hX₀ := filtrationDigit_eq_reduction t s ((Nat.lt_succ_self s).trans h) g X hX
  have hmatrix : (filtrationSquare g).1.1.1 =
      1 + filtrationScalar t (s + 1) • (X + ((2 ^ s : ℕ) : Coeff t) • (X * X)) := by
    change g.1.1.1 ^ 2 = _
    rw [hX, square_one_add_filtration]
  have hX₁ := filtrationDigit_eq_reduction t (s + 1) h (filtrationSquare g) _ hmatrix
  let r := reduce t
  let a := ((2 ^ s : ℕ) : Coeff t)
  change (filtrationDigit t (s + 1) h (filtrationSquare g)).1 =
    if s = 0 then _ else _
  rw [hX₁, hX₀, map_add]
  have hsmul : r.mapMatrix (a • (X * X)) = r a • r.mapMatrix (X * X) :=
    Matrix.ext fun i j => map_mul r a ((X * X) i j)
  change r.mapMatrix X + r.mapMatrix (a • (X * X)) =
    if s = 0 then r.mapMatrix X + r.mapMatrix X * r.mapMatrix X else r.mapMatrix X
  rw [hsmul, map_mul]
  have ha : r a = if s = 0 then 1 else 0 := by
    change reduce t (((2 ^ s : ℕ) : Coeff t)) = _
    rw [map_natCast, Nat.cast_pow, Nat.cast_two, show (2 : ZMod 2) = 0 by decide]
    by_cases hs : s = 0 <;> simp [hs]
  rw [ha]
  by_cases hs : s = 0 <;> simp [hs]

/-- After the first layer, every next-layer digit is attained by a square. -/
theorem exists_square_digit [Nonempty I] (t s : ℕ) (h : s + 1 < t) (hs : 0 < s) (X : TraceZero I) :
    ∃ g : filtration I t s, filtrationDigit t (s + 1) h (filtrationSquare g) = X := by
  obtain ⟨g, hg⟩ := filtrationDigit_surjective t s ((Nat.lt_succ_self s).trans h) X
  refine ⟨g, Subtype.ext ?_⟩
  rw [filtrationDigit_square, if_neg hs.ne', hg]

end QLDPCEncoding.CongruenceSeed
