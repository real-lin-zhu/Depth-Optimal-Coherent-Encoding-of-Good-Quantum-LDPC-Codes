import QLDPCEncoding.FieldMultiplier

namespace QLDPCEncoding.AdditiveFFT.BinaryField
variable {s : ℕ}

/-- Force intermediate words into finite arrays so recursive calls
reuse the entries rather than reevaluating a product at every access. -/
def freeze (x : Bits (Fin s)) : Bits (Fin s) :=
  let a := Vector.ofFn x
  fun i => a[i.val]

@[simp] theorem freeze_eq (x : Bits (Fin s)) : freeze x = x := by
  funext i
  simp [freeze]

def evalVanish (u : Word s) : List (Bits (Fin s)) → Bits (Fin s) → Bits (Fin s)
  | [], x => x
  | b::l, x =>
    let y := evalVanish u l x
    let z := evalVanish u l b
    freeze (multiply u y y + multiply u z y)

def vectorPower (u : Word s) (hs : 0 < s) (x : Bits (Fin s)) : ℕ → Bits (Fin s)
  | 0 => Pi.single (⟨0,hs⟩ : Fin s) 1
  | n+1 => freeze (multiply u (vectorPower u hs x n) x)

def evalFactor (u : Word s) (hs : 0 < s) (l : List (Bits (Fin s))) (b x : Bits (Fin s)) :=
  let y := evalVanish u l x
  let z := evalVanish u l b
  freeze (multiply u y (vectorPower u hs z (2^s-2)))

noncomputable section
variable [Fact (Irreducible (candidate (modulus s)))]

theorem evalVanish_eq (l : List (Bits (Fin s))) (x : Bits (Fin s)) :
    (powerCoordinates s).symm (evalVanish (modulus s) l x) =
      vanish (l.map (powerCoordinates s).symm) ((powerCoordinates s).symm x) := by
  induction l generalizing x with
  | nil => rfl
  | cons b l ih =>
    rw [evalVanish,freeze_eq,map_add,multiply_eq,multiply_eq,ih,ih,List.map_cons,vanish,pow_two]

theorem vectorPower_eq (hs : 0 < s) (x : Bits (Fin s)) (n : ℕ) :
    (powerCoordinates s).symm (vectorPower (modulus s) hs x n) =
      (powerCoordinates s).symm x ^ n := by
  induction n with
  | zero =>
    rw [vectorPower,expand,Finset.sum_eq_single (⟨0,hs⟩ : Fin s)]
    · simp
    · intro i _ hi; simp [Pi.single_eq_of_ne hi]
    · simp
  | succ n ih => rw [vectorPower,freeze_eq,multiply_eq,ih,pow_succ]

theorem evalFactor_eq (hs : 0 < s) (l : List (Bits (Fin s))) (b x : Bits (Fin s))
    (h : vanish (l.map (powerCoordinates s).symm) ((powerCoordinates s).symm b) ≠ 0) :
    (powerCoordinates s).symm (evalFactor (modulus s) hs l b x) =
      factor (l.map (powerCoordinates s).symm) ((powerCoordinates s).symm b)
        ((powerCoordinates s).symm x) := by
  let : Fintype (Extension s) := Fintype.ofEquiv _ (powerCoordinates s).symm.toEquiv
  have hp := FiniteField.pow_card_sub_one_eq_one _ h
  have ht : 2 ≤ 2^s := (show 2 = 2^1 by decide).le.trans
    (Nat.pow_le_pow_right (by decide) hs)
  rw [card,show 2^s-1 = 2^s-2+1 by omega,pow_succ] at hp
  unfold evalFactor factor
  rw [freeze_eq,multiply_eq,vectorPower_eq,evalVanish_eq,evalVanish_eq]
  exact (eq_div_iff h).mpr (by rw [mul_assoc,hp,mul_one])

/-- Generate the exact binary matrix of a normalized subspace polynomial. -/
theorem factor_matrix (hs : 0 < s) (l : List (Bits (Fin s))) (b x : Bits (Fin s))
    (h : vanish (l.map (powerCoordinates s).symm) ((powerCoordinates s).symm b) ≠ 0) :
    multiplier (modulus s) (evalFactor (modulus s) hs l b x) =
      matrix (powerCoordinates s) (factor (l.map (powerCoordinates s).symm)
        ((powerCoordinates s).symm b) ((powerCoordinates s).symm x)) := by
  rw [butterfly_matrix hs,evalFactor_eq hs l b x h]

end
end QLDPCEncoding.AdditiveFFT.BinaryField
