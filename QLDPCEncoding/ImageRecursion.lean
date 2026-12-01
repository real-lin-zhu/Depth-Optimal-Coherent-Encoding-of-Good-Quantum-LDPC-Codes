import QLDPCEncoding.CoreReductions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Dimensions of successive images

The ranks governing successive-image recursion are intrinsic to the
powers of the residual. The rank drops decrease, which gives the finite
rank plateau used in the congruence-family argument.
-/

namespace QLDPCEncoding

variable {V W : Type*} [AddCommGroup V] [Module Bit V] [Module.Finite Bit V]
  [AddCommGroup W] [Module Bit W] [Module.Finite Bit W]

noncomputable def imageRank (K : Module.End Bit V) (j : ℕ) : ℕ :=
  Module.finrank Bit (LinearMap.range (K ^ j))

theorem power_of_factorization (U : W →ₗ[Bit] V) (L : V →ₗ[Bit] W)
    (j : ℕ) :
    (U.comp L) ^ (j + 1) = U.comp (((L.comp U) ^ j).comp L) := by
  induction j with
  | zero =>
    ext x
    rfl
  | succ j ih =>
    rw [pow_succ' (U.comp L) (j + 1), ih, pow_succ' (L.comp U) j]
    rfl

theorem imageRank_of_factorization (U : W →ₗ[Bit] V) (L : V →ₗ[Bit] W)
    (hU : Function.Injective U) (hL : Function.Surjective L) (j : ℕ) :
    imageRank (U.comp L) (j + 1) = imageRank (L.comp U) j := by
  let S := LinearMap.range ((L.comp U) ^ j)
  have h := LinearMap.finrank_range_of_inj (f := U.comp S.subtype)
    (hU.comp S.subtype_injective)
  rw [LinearMap.range_comp, Submodule.range_subtype] at h
  rw [imageRank, power_of_factorization, LinearMap.range_comp,
    LinearMap.range_comp_of_range_eq_top _ (LinearMap.range_eq_top.mpr hL)]
  exact h

private theorem range_power_antitone (K : Module.End Bit V) (a b : ℕ) (h : a ≤ b) :
    LinearMap.range (K ^ b) ≤ LinearMap.range (K ^ a) := by
  rcases Nat.exists_eq_add_of_le h with ⟨c, rfl⟩
  rw [pow_add]
  exact LinearMap.range_comp_le_range _ _

private def restrictedKernel (K : Module.End Bit V) (S : Submodule Bit V) :
    LinearMap.ker (K.comp S.subtype) ≃ₗ[Bit] (S ⊓ LinearMap.ker K : Submodule Bit V) where
  toFun x := ⟨x.val.val, ⟨x.val.property, x.property⟩⟩
  invFun x := ⟨⟨x.val, x.property.1⟩, x.property.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem imageRank_succ_add_kernel (K : Module.End Bit V) (j : ℕ) :
    imageRank K (j + 1) +
      Module.finrank Bit (LinearMap.range (K ^ j) ⊓ LinearMap.ker K : Submodule Bit V) =
      imageRank K j := by
  let S := LinearMap.range (K ^ j)
  have h := (K.comp S.subtype).finrank_range_add_finrank_ker
  rw [(restrictedKernel K S).finrank_eq, LinearMap.range_comp, Submodule.range_subtype] at h
  rw [imageRank, imageRank, pow_succ', show LinearMap.range (K * K ^ j) = S.map K from
    LinearMap.range_comp _ _]
  exact h

theorem imageRank_drop_antitone (K : Module.End Bit V) {a b : ℕ} (h : a ≤ b) :
    imageRank K b - imageRank K (b + 1) ≤ imageRank K a - imageRank K (a + 1) := by
  have ha := imageRank_succ_add_kernel K a
  have hb := imageRank_succ_add_kernel K b
  have hc := Submodule.finrank_mono
    (inf_le_inf (range_power_antitone K a b h) le_rfl :
      LinearMap.range (K ^ b) ⊓ LinearMap.ker K ≤
        LinearMap.range (K ^ a) ⊓ LinearMap.ker K)
  omega

/-- The first rank drop bounds the losses throughout the succeeding interval. -/
theorem imageRank_plateau (K : Module.End Bit V) (a l : ℕ) :
    imageRank K a - l * (imageRank K a - imageRank K (a + 1)) ≤ imageRank K (a + l) := by
  apply Nat.sub_le_iff_le_add.mpr
  induction l with
  | zero => simp
  | succ l ih =>
    have h := imageRank_drop_antitone K (Nat.le_add_right a l)
    have hm := imageRank_succ_add_kernel K (a + l)
    have hstep : imageRank K (a + l) ≤
        imageRank K (a + l + 1) + (imageRank K a - imageRank K (a + 1)) := by omega
    have he := Nat.add_le_add_right hstep (l * (imageRank K a - imageRank K (a + 1)))
    rw [← Nat.add_assoc, Nat.succ_mul]
    omega

/-- A lower bound at the end of a certified plateau gives the finite
contribution of that whole interval to the dimension budget. -/
theorem imageRank_plateau_sum (K : Module.End Bit V) (a l r : ℕ)
    (h : r ≤ imageRank K a - l * (imageRank K a - imageRank K (a + 1))) :
    (l + 1) * r ≤ ∑ k ∈ Finset.range (l + 1), imageRank K (a + k) := by
  calc
    _ = ∑ _k ∈ Finset.range (l + 1), r := by simp
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro k hk
      have hs : k ≤ l := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
      have hm := Nat.mul_le_mul_right (imageRank K a - imageRank K (a + 1)) hs
      have hp := imageRank_plateau K a k
      omega

section Recursion

variable (Space : ℕ → Type*) [∀ i, AddCommGroup (Space i)] [∀ i, Module Bit (Space i)]
  [∀ i, Module.Finite Bit (Space i)]

/-- Every sequence of full-rank image factorizations has the same
dimensions, given by the powers of its initial residual. -/
theorem imageRank_along_recursion
    (K : ∀ i, Module.End Bit (Space i))
    (U : ∀ i, Space (i + 1) →ₗ[Bit] Space i)
    (L : ∀ i, Space i →ₗ[Bit] Space (i + 1))
    (hK : ∀ i, K i = (U i).comp (L i)) (hnext : ∀ i, K (i + 1) = (L i).comp (U i))
    (hU : ∀ i, Function.Injective (U i)) (hL : ∀ i, Function.Surjective (L i))
    (a b : ℕ) : imageRank (K a) b = Module.finrank Bit (Space (a + b)) := by
  induction b generalizing a with
  | zero =>
    rw [imageRank, pow_zero, Module.End.one_eq_id, LinearMap.range_id, finrank_top,
      Nat.add_zero]
  | succ b ih =>
    rw [hK a, imageRank_of_factorization (U a) (L a) (hU a) (hL a),
      ← hnext a, ih (a + 1)]
    rw [show a + 1 + b = a + (b + 1) by omega]

end Recursion

end QLDPCEncoding
