import QLDPCEncoding.BorrowedInverse

/-! Sections 5.3–5.5. The filtration is indexed by the minimum retained degree.
The argument uses only the one-step inclusion, so it also applies to block matrices. -/
namespace QLDPCEncoding
namespace DegreeCorrection
noncomputable section

variable {V : Type*} [AddCommGroup V] [Module Bit V]

def Raises (F : ℕ → Submodule Bit V) (T : Module.End Bit V) (z : ℕ) : Prop :=
  ∀ j x, x ∈ F j → T x ∈ F (j + z)

theorem Raises.pow {F : ℕ → Submodule Bit V} {T : Module.End Bit V}
    (h : Raises F T 1) (n : ℕ) : Raises F (T ^ n) n := by
  intro j x hx
  induction n with
  | zero => simpa using hx
  | succ n ih =>
    rw [pow_succ', Module.End.mul_apply, ← Nat.add_assoc]
    exact h _ _ ih

def trial (U B : Module.End Bit V) (z : ℕ) := B * (U * B) ^ (z - 1)

/-- Lemma 5, including the noncommuting order of the lifted inverse. -/
theorem lifted (F : ℕ → Submodule Bit V) (U B : Module.End Bit V)
    (h : Raises F (1 + U * B) 1) (k : ℕ) :
    1 + U * trial U B (2 ^ k) = (1 + U * B) ^ (2 ^ k : ℕ) ∧
    Raises F (1 + U * trial U B (2 ^ k)) (2 ^ k) := by
  have he : 1 + U * trial U B (2 ^ k) = (1 + U * B) ^ (2 ^ k : ℕ) := by
    rw [trial, ← mul_assoc, ← pow_succ', Nat.sub_add_cancel (Nat.two_pow_pos k),
      add_pow_dyadic binary_add_self (Commute.one_left _), one_pow]
  exact ⟨he, he.symm ▸ h.pow _⟩

theorem periodTrial (F : ℕ → Submodule Bit V) (U : Module.End Bit V)
    {p : ℕ} (hp : 0 < p) (h : Raises F (1 + U ^ p) 1) (k : ℕ) :
    Raises F (1 + U * U ^ (p * 2 ^ k - 1)) (2 ^ k) := by
  have h' := h.pow (2 ^ k)
  rw [add_pow_dyadic binary_add_self (Commute.one_left _), one_pow, ← pow_mul] at h'
  rw [← pow_succ', Nat.sub_add_cancel (Nat.mul_pos hp (Nat.two_pow_pos k))]
  exact h'

/-- Lemma 6. The high solver need only agree with the inverse on the upper tail. -/
theorem exactCorrection (F : ℕ → Submodule Bit V) (U : V ≃ₗ[Bit] V)
    (P : Module.End Bit V) (high : V → V) (a z : ℕ)
    (hP : Raises F (1 + U.toLinearMap * P) z)
    (hh : ∀ e ∈ F (a + z), high e = U.symm e)
    (x low : V) (hl : x + U low ∈ F a) :
    let w := x + U low
    let e := w + U (P w)
    e ∈ F (a + z) ∧ U.symm x = low + P w + high e := by
  intro w e
  have he : e ∈ F (a + z) := hP a w hl
  refine ⟨he, ?_⟩
  rw [hh e he]
  apply U.injective
  rw [U.apply_symm_apply, map_add, map_add, U.apply_symm_apply]
  change x = U low + U (P w) + (x + U low + U (P w))
  rw [add_assoc x, ← add_assoc, add_comm _ x, add_assoc, binary_add_self, add_zero]

/-- Compute the lower tail, the trial and the upper tail, then reverse the
trial. The low and high maps act only on their respective retained coefficients.
The two round banks can contain arbitrary data at entry. -/
def lineAdder (U R B low high : Module.End Bit V) (n : ℕ)
    (x y : V) (banks : V × V) : V × (V × V) :=
  let u := low x
  let w := x + U u
  let result := borrowedAdd R n w 0 banks
  let v := B result.1
  let e := w + U v
  (y + (u + v + high e), result.2)

theorem lineAdder_correct (F : ℕ → Submodule Bit V) (U : V ≃ₗ[Bit] V)
    (R B low high : Module.End Bit V) (a k z : ℕ)
    (hP : Raises F (1 + U.toLinearMap * (B * R ^ (2 ^ k - 1 : ℕ))) z)
    (hl : ∀ x, x + U (low x) ∈ F a)
    (hh : ∀ e ∈ F (a + z), high e = U.symm e)
    (x y : V) (banks : V × V) :
    lineAdder U.toLinearMap R B low high (2 ^ k) x y banks = (y + U.symm x, banks) := by
  have he := exactCorrection F U (B * R ^ (2 ^ k - 1 : ℕ)) high a z hP hh x (low x) (hl x)
  simp only [lineAdder, borrowedAdd_dyadic, zero_add, LinearEquiv.coe_coe]
  rw [he.2]
  rfl

theorem liftedAdder (F : ℕ → Submodule Bit V) (U : V ≃ₗ[Bit] V)
    (B low high : Module.End Bit V) (a k : ℕ)
    (h : Raises F (1 + U.toLinearMap * B) 1)
    (hl : ∀ x, x + U (low x) ∈ F a)
    (hh : ∀ e ∈ F (a + 2 ^ k), high e = U.symm e)
    (x y : V) (banks : V × V) :
    lineAdder U.toLinearMap (U.toLinearMap * B) B low high (2 ^ k) x y banks =
      (y + U.symm x, banks) :=
  lineAdder_correct F U _ _ low high a k (2 ^ k) (lifted F _ _ h k).2 hl hh x y banks

theorem seedAdder (F : ℕ → Submodule Bit V) (U : V ≃ₗ[Bit] V)
    (low high : Module.End Bit V) (a j k : ℕ)
    (h : Raises F (1 + U.toLinearMap ^ (2 ^ j : ℕ)) 1)
    (hl : ∀ x, x + U (low x) ∈ F a)
    (hh : ∀ e ∈ F (a + 2 ^ k), high e = U.symm e)
    (x y : V) (banks : V × V) :
    lineAdder U.toLinearMap U.toLinearMap 1 low high (2 ^ (j + k)) x y banks =
      (y + U.symm x, banks) := by
  apply lineAdder_correct F U _ _ low high a (j + k) (2 ^ k) _ hl hh
  rw [one_mul, pow_add]
  exact periodTrial F _ (Nat.two_pow_pos j) h k

/-- Lemma 9. Execute both loads, forward circuits, readouts and uncomputations
on the same arbitrary initial workspace. -/
theorem borrow {W : Type*} [AddCommGroup W] [Module Bit W]
    (A : W ≃ₗ[Bit] W) (J : V →ₗ[Bit] W) (P : W →ₗ[Bit] V)
    (T : Module.End Bit V) (h : ∀ v, P (A (J v)) = T v) (w : W) (v y : V) :
    let b := A (w + J v)
    let c := A (A.symm b + J v)
    (A.symm c, y + P b + P c) = (w, y + T v) := by
  dsimp only
  simp only [A.symm_apply_apply, add_assoc w, binary_add_self, add_zero]
  rw [map_add, map_add, h, add_assoc, add_comm (P (A w)) (T v), add_assoc,
    binary_add_self, add_zero]

end
end DegreeCorrection
end QLDPCEncoding
