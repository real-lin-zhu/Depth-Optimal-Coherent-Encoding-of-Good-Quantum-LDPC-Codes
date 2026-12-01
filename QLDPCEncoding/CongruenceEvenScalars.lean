import QLDPCEncoding.CongruenceGenerators

/-!
# The additive group of even congruence coefficients

Doubling integer representatives factors through the cyclic group
of order `2^t` and gives all the even elements modulo `2^(t+1)`.
-/

namespace QLDPCEncoding.CongruenceSeed

private def doubledIntCast (t : ℕ) : ℤ →+ Coeff t where
  toFun z := 2 * (z : Coeff t)
  map_zero' := by simp
  map_add' a b := by simp [Int.cast_add, mul_add]

private theorem doubledIntCast_modulus (t : ℕ) : doubledIntCast t ((2 ^ t : ℕ) : ℤ) = 0 := by
  change (2 : Coeff t) * (((2 ^ t : ℕ) : ℤ) : Coeff t) = 0
  rw [Int.cast_natCast]
  calc
    _ = ((2 * 2 ^ t : ℕ) : Coeff t) := by rw [Nat.cast_mul, Nat.cast_two]
    _ = ((2 ^ (t + 1) : ℕ) : Coeff t) := congrArg (fun n : ℕ => (n : Coeff t)) (pow_succ' (2 : ℕ) t).symm
    _ = 0 := ZMod.natCast_self _

/-- The additive map identifying a cyclic coordinate with the even
coefficient it contributes to a transvection. -/
def evenScalar (t : ℕ) : ZMod (2 ^ t) →+ Coeff t :=
  ZMod.lift (2 ^ t) ⟨doubledIntCast t, doubledIntCast_modulus t⟩

@[simp] theorem evenScalar_intCast (t : ℕ) (z : ℤ) :
    evenScalar t (z : ZMod (2 ^ t)) = (2 : Coeff t) * (z : Coeff t) :=
  ZMod.lift_coe _ _ _

theorem evenScalar_int_mul (t : ℕ) (z : ℤ) (x : ZMod (2 ^ t)) :
    evenScalar t ((z : ZMod (2 ^ t)) * x) = (z : Coeff t) * evenScalar t x := by
  obtain ⟨w, rfl⟩ := ZMod.intCast_surjective x
  rw [← Int.cast_mul, evenScalar_intCast, evenScalar_intCast, Int.cast_mul]
  ring

theorem reduce_evenScalar (t : ℕ) (x : ZMod (2 ^ t)) : reduce t (evenScalar t x) = 0 := by
  obtain ⟨z, rfl⟩ := ZMod.intCast_surjective x
  rw [evenScalar_intCast, map_mul, reduce_two, zero_mul]

/-- An even coefficient, indexed by its cyclic coordinate. -/
def evenScalarEntry (t : ℕ) (x : ZMod (2 ^ t)) : EvenEntry t := ⟨evenScalar t x, reduce_evenScalar t x⟩

theorem evenScalarEntry_surjective (t : ℕ) : Function.Surjective (evenScalarEntry t) := by
  intro y
  obtain ⟨i, rfl⟩ := (evenDigitEquiv t).surjective y
  refine ⟨(i.val : ZMod (2 ^ t)), Subtype.ext ?_⟩
  change evenScalar t (i.val : ZMod (2 ^ t)) = ((2 * i.val : ℕ) : Coeff t)
  rw [← Int.cast_natCast, evenScalar_intCast, Int.cast_natCast, Nat.cast_mul, Nat.cast_ofNat]

end QLDPCEncoding.CongruenceSeed
