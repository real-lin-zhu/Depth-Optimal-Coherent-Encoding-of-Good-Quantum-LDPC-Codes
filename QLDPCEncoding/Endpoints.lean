import QLDPCEncoding.BorrowedInverse

/-!
# Systematic line endpoints

After the local change (C) in Section 2.2, the first endpoint is the
projection to (u) and the second is (W_0u+Mv+W_fz). The inverse adder
is exactly the shear required to separate the endpoints.
-/

namespace QLDPCEncoding

variable {P F : Type*} [AddCommGroup P] [Module Bit P] [AddCommGroup F] [Module Bit F]

/-- An inverse from a certified period, with no finite-dimensionality premise. -/
def equivOfPeriod (U : Module.End Bit P) {T : ℕ} (hT : 0 < T) (h : U ^ T = 1) :
    P ≃ₗ[Bit] P :=
  LinearEquiv.ofLinearMap U (U ^ (T - 1))
    (mul_predecessor_pow U hT h) (predecessor_pow_mul U hT h)

@[simp] theorem equivOfPeriod_apply (U : Module.End Bit P) {T : ℕ}
    (hT : 0 < T) (h : U ^ T = 1) (x : P) :
    equivOfPeriod U hT h x = U x := rfl

/-- An invertible binary normalization and a nilpotent residual certify a pivot. -/
def pivotOfNilpotent (M : Module.End Bit P) (N : P ≃ₗ[Bit] P) {ell j : ℕ}
    (hresidual : (N.toLinearMap * M - 1) ^ ell = 0) (hj : ell ≤ 2 ^ j) :
    P ≃ₗ[Bit] P :=
  (equivOfPeriod (N.toLinearMap * M) (pow_pos (by decide : 0 < (2 : ℕ)) j) (by
    simpa only [add_sub_cancel] using period_of_nilpotent _ hresidual hj)).trans N.symm

@[simp] theorem pivotOfNilpotent_apply (M : Module.End Bit P) (N : P ≃ₗ[Bit] P)
    {ell j : ℕ} (hresidual : (N.toLinearMap * M - 1) ^ ell = 0) (hj : ell ≤ 2 ^ j)
    (x : P) : pivotOfNilpotent M N hresidual hj x = M x := by
  simp [pivotOfNilpotent, Module.End.mul_apply]

variable (M : P ≃ₗ[Bit] P) (W₀ : Module.End Bit P) (Wf : F →ₗ[Bit] P)

/-- The nontrivial load in the normalized second endpoint. -/
def endpointLoad : P × F →ₗ[Bit] P := W₀.coprod Wf

/-- Second endpoint after the binary local change of basis. -/
def lowerEndpoint : P × P × F →ₗ[Bit] P where
  toFun x := M x.2.1 + endpointLoad W₀ Wf (x.1, x.2.2)
  map_add' x y := by
    simp only [Prod.snd_add, Prod.fst_add, map_add, endpointLoad, LinearMap.coprod_apply]
    abel
  map_smul' a x := by
    simp [endpointLoad, smul_add]

/-- The self-inverse change of line coordinates in equation (2.2). -/
def endpointShear : (P × P × F) ≃ₗ[Bit] (P × P × F) :=
  let update : P × P × F →ₗ[Bit] P × P × F :=
    { toFun := fun x => (x.1, x.2.1 + M.symm (endpointLoad W₀ Wf (x.1, x.2.2)), x.2.2)
      map_add' := by
        intro x y
        apply Prod.ext
        · rfl
        · apply Prod.ext
          · simp only [endpointLoad, Prod.snd_add, Prod.fst_add, LinearMap.coprod_apply, map_add]
            abel
          · rfl
      map_smul' := by
        intro a x
        simp [endpointLoad, smul_add] }
  LinearEquiv.ofLinearMap update update
    (by ext x <;> simp [update, add_assoc, binary_add_self])
    (by ext x <;> simp [update, add_assoc, binary_add_self])

@[simp] theorem endpointShear_apply (x : P × P × F) :
    endpointShear M W₀ Wf x =
      (x.1, x.2.1 + M.symm (endpointLoad W₀ Wf (x.1, x.2.2)), x.2.2) := rfl

theorem endpoints_separate (x : P × P × F) :
    ((endpointShear M W₀ Wf x).1, lowerEndpoint M W₀ Wf (endpointShear M W₀ Wf x)) =
      (x.1, M x.2.1) := by
  simp [lowerEndpoint, add_assoc, binary_add_self]

theorem stacked_endpoints_surjective :
    Function.Surjective (fun x : P × P × F => (x.1, lowerEndpoint M W₀ Wf x)) := by
  intro y
  refine ⟨endpointShear M W₀ Wf (y.1, M.symm y.2, 0), ?_⟩
  exact (endpoints_separate M W₀ Wf _).trans (by simp)

/-- The common kernel is parametrized by the original free coordinates. -/
theorem line_word_iff (x : P × P × F) :
    (x.1 = 0 ∧ lowerEndpoint M W₀ Wf x = 0) ↔
      x = endpointShear M W₀ Wf (0, 0, x.2.2) := by
  constructor
  · rintro ⟨hx, he⟩
    have he' : M x.2.1 = endpointLoad W₀ Wf (0, x.2.2) := by
      change M x.2.1 + endpointLoad W₀ Wf (x.1, x.2.2) = 0 at he
      simpa [hx, add_assoc, binary_add_self] using
        congrArg (· + endpointLoad W₀ Wf (x.1, x.2.2)) he
    exact Prod.ext hx (Prod.ext (by simpa using congrArg M.symm he') rfl)
  · intro h
    have hends := endpoints_separate M W₀ Wf (0, 0, x.2.2)
    rw [← h] at hends
    exact ⟨congrArg Prod.fst hends, by simpa using congrArg Prod.snd hends⟩

end QLDPCEncoding
