import QLDPCEncoding.Algebra

/-!
# Periodic inverse addition

Two passes through the reversible bank round of Section 3 cancel the
unknown work value. The lower-left block of a dyadic power is proved here
over an arbitrary binary module, so it also applies to the right action.
-/

namespace QLDPCEncoding

variable {A B : Type*} [AddCommGroup A] [Module Bit A] [AddCommGroup B] [Module Bit B]

/-- The bank round sends `(a,b)` to `(b,a+Ub)`. -/
def bankRound (U : Module.End Bit B) : (B × B) ≃ₗ[Bit] (B × B) where
  toFun w := (w.2, w.1 + U w.2)
  invFun w := (w.2 + U w.1, w.1)
  left_inv w := by simp [add_assoc, binary_add_self]
  right_inv w := by simp [add_assoc, binary_add_self]
  map_add' w v := by
    apply Prod.ext
    · rfl
    · simp only [Prod.fst_add, Prod.snd_add, map_add]
      abel
  map_smul' r w := by simp

@[simp] theorem bankRound_apply (U : Module.End Bit B) (w : B × B) :
    bankRound U w = (w.2, w.1 + U w.2) := rfl

@[simp] theorem bankRound_symm_apply (U : Module.End Bit B) (w : B × B) :
    (bankRound U).symm w = (w.2 + U w.1, w.1) := rfl

private def bothBanks (U : Module.End Bit B) : Module.End Bit (B × B) :=
  U.prodMap U

private theorem bothBanks_commute_round (U : Module.End Bit B) :
    Commute (bothBanks U) (bankRound U).toLinearMap := by
  apply LinearMap.ext
  intro w
  change (U w.2, U (w.1 + U w.2)) = (U w.2, U w.1 + U (U w.2))
  rw [map_add]

private theorem round_sq (U : Module.End Bit B) :
    (bankRound U).toLinearMap ^ 2 = 1 + bothBanks U * (bankRound U).toLinearMap := by
  apply LinearMap.ext
  intro w
  rw [pow_two]
  change (w.1 + U w.2, w.2 + U (w.1 + U w.2)) =
    (w.1 + U w.2, w.2 + U (w.1 + U w.2))
  rfl

private theorem bothBanks_pow_apply (U : Module.End Bit B) (n : ℕ) (w : B × B) :
    (bothBanks U ^ n) w = ((U ^ n) w.1, (U ^ n) w.2) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [pow_succ', Module.End.mul_apply, ih]
    rfl

private theorem doubling (U : Module.End Bit B) (j : ℕ) :
    (bankRound U).toLinearMap ^ (2 ^ (j + 1) : ℕ) =
      1 + bothBanks U ^ (2 ^ j : ℕ) * (bankRound U).toLinearMap ^ (2 ^ j : ℕ) := by
  rw [pow_succ' (2 : ℕ), pow_mul, round_sq, add_pow_dyadic binary_add_self
    (Commute.one_left _), one_pow, (bothBanks_commute_round U).mul_pow]

/-- On a load entering the first bank, the second bank gives `U^(T-1)`
when `T = 2^j`. No hypothesis about the order of `U` is needed here. -/
theorem dyadic_readout (U : Module.End Bit B) (j : ℕ) (x : B) :
    (((bankRound U).toLinearMap ^ (2 ^ j : ℕ)) (x, 0)).2 =
      (U ^ ((2 ^ j : ℕ) - 1)) x := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [doubling, LinearMap.add_apply, Module.End.mul_apply, bothBanks_pow_apply]
    change 0 + (U ^ (2 ^ j : ℕ)) (((bankRound U).toLinearMap ^ (2 ^ j : ℕ)) (x, 0)).2 = _
    rw [zero_add, ih, ← Module.End.mul_apply, ← pow_add]
    have hT : 0 < (2 : ℕ) ^ j := pow_pos (by decide) _
    have he : (2 : ℕ) ^ j + (2 ^ j - 1) = 2 ^ (j + 1) - 1 := by
      rw [pow_succ, Nat.mul_two]
      omega
    rw [he]

/-- The traverse used in a pass, given as an invertible map so that the reverse
traversal can be applied to an arbitrary work value. -/
def traverse (U : Module.End Bit B) : ℕ → (B × B) ≃ₗ[Bit] (B × B)
  | 0 => LinearEquiv.refl Bit _
  | n + 1 => (traverse U n).trans (bankRound U)

theorem traverse_apply (U : Module.End Bit B) (n : ℕ) (w : B × B) :
    traverse U n w = ((bankRound U).toLinearMap ^ n) w := by
  induction n with
  | zero => rfl
  | succ n ih => rw [traverse, LinearEquiv.trans_apply, ih, pow_succ', Module.End.mul_apply]; rfl

/-- Load, traverse, read out, reverse the traverse, then undo the load. -/
def readPass (D : (B × B) ≃ₗ[Bit] (B × B)) (load : B)
    (target : B) (work : B × B) : B × (B × B) :=
  let state := D (work + (load, 0))
  (target + state.2, D.symm state + (load, 0))

theorem readPass_eq (D : (B × B) ≃ₗ[Bit] (B × B)) (load target : B) (work : B × B) :
    readPass D load target work = (target + (D (work + (load, 0))).2, work) := by
  simp [readPass, add_assoc, binary_add_self]

/-- A loaded pass followed by an unloaded pass on the same two banks. -/
def borrowedAdd (U : Module.End Bit B) (T : ℕ) (load target : B) (work : B × B) :
    B × (B × B) :=
  let first := readPass (traverse U T) load target work
  readPass (traverse U T) 0 first.1 first.2

theorem borrowedAdd_dyadic (U : Module.End Bit B) (j : ℕ) (load target : B)
    (work : B × B) :
    borrowedAdd U (2 ^ j) load target work =
      (target + (U ^ ((2 ^ j : ℕ) - 1)) load, work) := by
  rw [borrowedAdd, readPass_eq]
  simp only [readPass_eq, Prod.mk_zero_zero, add_zero, Prod.mk.injEq, and_true,
    map_add, Prod.snd_add]
  rw [add_assoc, add_right_comm (traverse U (2 ^ j) work).2, binary_add_self, zero_add,
    traverse_apply, dyadic_readout]

/-- A period of the normalized pivot gives the inverse of the original pivot
on every load, including when the target and both work banks already hold data. -/
theorem borrowedInverse
    (M N : B ≃ₗ[Bit] B) (W : A →ₗ[Bit] B) (j : ℕ)
    (hperiod : (N.toLinearMap * M.toLinearMap) ^ (2 ^ j : ℕ) = 1)
    (input : A) (target : B) (work : B × B) :
    borrowedAdd (N.toLinearMap * M.toLinearMap) (2 ^ j) (N (W input)) target work =
      (target + M.symm (W input), work) := by
  rw [borrowedAdd_dyadic]
  have h := predecessor_pow_mul _ (pow_pos (by decide : 0 < (2 : ℕ)) j) hperiod
  have hx := congrArg (fun L : Module.End Bit B => L (M.symm (W input))) h
  simpa only [Module.End.mul_apply, Module.End.one_apply, LinearEquiv.coe_coe,
    LinearEquiv.apply_symm_apply] using congrArg (fun x => (target + x, work)) hx

end QLDPCEncoding
