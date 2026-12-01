import QLDPCEncoding.NativeEndpointRank

/-!
# Rank on inverse-label pairs

On each pair, adding the two columns gives a single matrix on the
pair indices. Its surjectivity is equivalent to the full stacked
rank test. The change from the two original halves to one half and
their sum is a bijection of binary matrices.
-/

namespace QLDPCEncoding

variable {C B G : Type*} [Group G]

def pairedMatrixHalf (F : Matrix C (Bool × B) Bit) (b : Bool) : Matrix C B Bit :=
  Matrix.of fun c i => F c (b, i)

def pairedMatrixSum (F : Matrix C (Bool × B) Bit) : Matrix C B Bit :=
  pairedMatrixHalf F false + pairedMatrixHalf F true

/-- Uniformly choosing both halves amounts to uniformly choosing
their sum and their first half. -/
def pairedMatrixSumEquiv (C B : Type*) :
    Matrix C (Bool × B) Bit ≃ Matrix C B Bit × Matrix C B Bit where
  toFun F := (pairedMatrixSum F, pairedMatrixHalf F false)
  invFun p := Matrix.of fun c q => if q.1 then p.1 c q.2 + p.2 c q.2 else p.2 c q.2
  left_inv F := by
    apply Matrix.ext
    rintro c ⟨b, i⟩
    cases b
    · rfl
    · change F c (false, i) + F c (true, i) + F c (false, i) = F c (true, i)
      rw [add_comm (F c (false, i)), add_assoc, bit_add_self, add_zero]
  right_inv p := by
    refine Prod.ext (Matrix.ext fun c i => ?_) rfl
    change p.2 c i + (p.1 c i + p.2 c i) = p.1 c i
    rw [add_left_comm, bit_add_self, add_zero]

variable [Fintype C] [Fintype B]

omit [Fintype C] in
private theorem augmentedEndpointStack_apply_false (L : PairedLabels (Bool × B) G)
    (F : Matrix C (Bool × B) Bit) (x : Bits (Bool × B)) (c : C) :
    (augmentedEndpointStack L F).mulVec x (false, c) =
      (pairedMatrixHalf F false).mulVec (fun i => x (false, i)) c +
        (pairedMatrixHalf F true).mulVec (fun i => x (true, i)) c := by
  simp [Matrix.mulVec, dotProduct, augmentedEndpointStack, pairedMatrixHalf, Fintype.sum_prod_type, add_comm]

omit [Fintype C] in
private theorem augmentedEndpointStack_apply_true (L : PairedLabels (Bool × B) G)
    (hσ : ∀ p, L.inverse p = (!p.1, p.2))
    (F : Matrix C (Bool × B) Bit) (x : Bits (Bool × B)) (c : C) :
    (augmentedEndpointStack L F).mulVec x (true, c) =
      (pairedMatrixHalf F true).mulVec (fun i => x (false, i)) c +
        (pairedMatrixHalf F false).mulVec (fun i => x (true, i)) c := by
  simp [Matrix.mulVec, dotProduct, augmentedEndpointStack, pairedMatrixHalf, hσ, Fintype.sum_prod_type, add_comm]

omit [Fintype C] in
private theorem augmentedEndpointStack_apply_sum (L : PairedLabels (Bool × B) G)
    (hσ : ∀ p, L.inverse p = (!p.1, p.2))
    (F : Matrix C (Bool × B) Bit) (x : Bits (Bool × B)) (c : C) :
    (pairedMatrixSum F).mulVec (fun i => x (false, i) + x (true, i)) c =
      (augmentedEndpointStack L F).mulVec x (false, c) + (augmentedEndpointStack L F).mulVec x (true, c) := by
  rw [augmentedEndpointStack_apply_false, augmentedEndpointStack_apply_true L hσ]
  let x₀ : Bits B := fun i => x (false, i)
  let x₁ : Bits B := fun i => x (true, i)
  let U := pairedMatrixHalf F false
  let V := pairedMatrixHalf F true
  change (U + V).mulVec (x₀ + x₁) c =
    U.mulVec x₀ c + V.mulVec x₁ c + (V.mulVec x₀ c + U.mulVec x₁ c)
  simp only [Matrix.add_mulVec, Matrix.mulVec_add, Pi.add_apply]
  abel

omit [Fintype C] in
/-- The actual augmented endpoint stack has full row rank exactly
when the summed matrix on the label pairs has full row rank. -/
theorem augmentedEndpointStack_surjective_iff_pairedSum (L : PairedLabels (Bool × B) G)
    (hσ : ∀ p, L.inverse p = (!p.1, p.2)) (F : Matrix C (Bool × B) Bit) :
    Function.Surjective (augmentedEndpointStack L F).mulVec ↔ Function.Surjective (pairedMatrixSum F).mulVec := by
  constructor
  · intro h y
    obtain ⟨x, hx⟩ := h fun p => if p.1 then 0 else y p.2
    refine ⟨fun i => x (false, i) + x (true, i), funext fun c => ?_⟩
    rw [augmentedEndpointStack_apply_sum L hσ, hx]
    simp
  · intro h y
    let U := pairedMatrixHalf F false
    let V := pairedMatrixHalf F true
    obtain ⟨u, hu⟩ := h fun c => y (false, c) + y (true, c)
    obtain ⟨v, hv⟩ := h fun c => y (false, c) + U.mulVec u c
    let x : Bits (Bool × B) := fun p => if p.1 then v p.2 else u p.2 + v p.2
    have hxsum : (fun i => x (false, i) + x (true, i)) = u := by
      funext i
      change u i + v i + v i = u i
      rw [add_assoc, bit_add_self, add_zero]
    have hfalse (c : C) : (augmentedEndpointStack L F).mulVec x (false, c) = y (false, c) := by
      rw [augmentedEndpointStack_apply_false]
      change U.mulVec (u + v) c + V.mulVec v c = y (false, c)
      have he : U.mulVec (u + v) + V.mulVec v = U.mulVec u + (pairedMatrixSum F).mulVec v := by
        rw [Matrix.mulVec_add]
        change (U.mulVec u + U.mulVec v) + V.mulVec v = U.mulVec u + (U + V).mulVec v
        rw [Matrix.add_mulVec, add_assoc]
      have hf := congrFun he c
      change U.mulVec (u + v) c + V.mulVec v c = U.mulVec u c + (pairedMatrixSum F).mulVec v c at hf
      rw [hf, hv]
      change U.mulVec u c + (y (false, c) + U.mulVec u c) = y (false, c)
      rw [add_left_comm, bit_add_self, add_zero]
    refine ⟨x, funext ?_⟩
    rintro ⟨b, c⟩
    cases b
    · exact hfalse c
    · have hs := augmentedEndpointStack_apply_sum L hσ F x c
      rw [hxsum, hu, hfalse] at hs
      exact add_left_cancel hs.symm

end QLDPCEncoding
