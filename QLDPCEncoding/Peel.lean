import QLDPCEncoding.TailEvaluation
import Mathlib.Data.Finset.Sum
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

/-! Substitution and degree classes in the evaluation recursion of Appendix E. -/
namespace QLDPCEncoding.TailEvaluation
noncomputable section
open Finset
variable {W U : Type}

/-- Each coefficient belongs to precisely one peeled row and one suffix. -/
def partition : Finset (W ⊕ U) ≃ Finset W × Finset U where
  toFun S := (S.toLeft,S.toRight)
  invFun p := p.1.disjSum p.2
  left_inv _ := toLeft_disjSum_toRight
  right_inv p := by simp

variable (f : Bits (Finset (W ⊕ U))) (x : Finset W) (y : Finset U)

theorem peel :
    ∑ S ∈ (x.disjSum y).powerset, f S =
      ∑ a ∈ x.powerset, ∑ b ∈ y.powerset, f (a.disjSum b) := by
  rw [← sum_product (f := fun p : Finset W × Finset U => f (p.1.disjSum p.2))]
  refine sum_bij' (fun S _ => (S.toLeft,S.toRight)) (fun p _ => p.1.disjSum p.2) ?_ ?_ ?_ ?_ ?_
  · intro S h
    simpa only [mem_product,mem_powerset,subset_disjSum] using h
  · intro p h
    obtain ⟨ha,hb⟩ := mem_product.mp h
    exact mem_powerset.mpr (disjSum_mono (mem_powerset.mp ha) (mem_powerset.mp hb))
  · intro S _
    exact toLeft_disjSum_toRight
  · intro p _
    simp
  · intro S _
    exact congrArg f toLeft_disjSum_toRight.symm

/-- Initial substitution is linear and acts independently on each suffix. -/
def substitute (x : Finset W) : Bits (Finset (W ⊕ U)) →ₗ[Bit] Bits (Finset U) where
  toFun f b := ∑ a ∈ x.powerset, f (a.disjSum b)
  map_add' f g := by ext b; simp [sum_add_distrib]
  map_smul' c f := by ext b; simp [mul_sum]

theorem sliced :
    ∑ S ∈ (x.disjSum y).powerset, f S =
      ∑ b ∈ y.powerset, substitute x f b := by
  rw [peel,sum_comm]
  rfl

theorem slicedCap (k : ℕ) (hf : ∀ S, k < S.card → f S = 0) (hy : k < y.card) :
    substitute x f y = 0 := by
  apply sum_eq_zero
  intro a _
  exact hf _ (by rw [card_disjSum]; omega)

/-- A negative residual cap yields an entirely zero row. -/
theorem rowCap (k : ℕ) (hf : ∀ S, k < S.card → f S = 0)
    (h : k < x.card ∨ k - x.card < y.card) : f (x.disjSum y) = 0 :=
  hf _ (by rw [card_disjSum]; omega)

variable [Fintype W]

/-- Regroup the peeled table by degree before the row interpolation step. -/
theorem classes :
    ∑ S ∈ (x.disjSum y).powerset, f S =
      ∑ i ∈ range (Fintype.card W + 1),
        ∑ a ∈ x.powerset.filter (fun a => a.card = i),
          ∑ b ∈ y.powerset, f (a.disjSum b) := by
  rw [peel]
  simp_rw [sum_filter]
  rw [sum_comm (s := range _)]
  apply sum_congr rfl
  intro a _
  have h : a.card ∈ range (Fintype.card W + 1) :=
    mem_range.mpr (Nat.lt_succ_of_le (card_le_univ a))
  simp [h]

theorem slicedVolume [Fintype U] :
    Fintype.card (Finset W) * Fintype.card (Finset U) =
      Fintype.card (Finset (W ⊕ U)) := by
  rw [← Fintype.card_prod]
  exact (Fintype.card_congr partition).symm

end
end QLDPCEncoding.TailEvaluation
