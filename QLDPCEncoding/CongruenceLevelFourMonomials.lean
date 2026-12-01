import QLDPCEncoding.CongruenceLevelFourAddresses
import QLDPCEncoding.AugmentationWords
import Mathlib.Algebra.BigOperators.Ring.List
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.LinearAlgebra.Dimension.OrzechProperty

/-!
# Ordered augmentation monomials of the level-four kernels

The bounded powers of the generator differences give a basis over
`F₂`. The binomial expansion replaces each group-coordinate power
by a linear combination of difference powers in the same order.
-/

namespace QLDPCEncoding.CongruenceSeed

noncomputable section

variable (I : Type*) [Fintype I] [DecidableEq I] [Nonempty I]

/-- Evaluate the powers of the generator differences in the fixed
trace-zero coordinate order. -/
def levelFourMonomial (t : ℕ) (e : LevelFourIndex I → ℕ) : MonoidAlgebra Bit (LevelFour I t) :=
  (List.ofFn fun i => augmentationDifference (levelFourGen I i t) ^ (e i)).prod

theorem levelFourDifference_pow_cap (t : ℕ) (i : LevelFourIndex I) :
    augmentationDifference (levelFourGen I i t) ^ (2 ^ t : ℕ) = 0 := by
  rw [← augmentationDifference_dyadic, levelFour_pow_card_coordinate, augmentationDifference_one]

theorem levelFourMonomial_eq_zero_of_exponent_ge {t : ℕ} (e : LevelFourIndex I → ℕ)
    (i : LevelFourIndex I) (hi : 2 ^ t ≤ e i) : levelFourMonomial I t e = 0 := by
  let d := augmentationDifference (levelFourGen I i t)
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hi
  have hz : d ^ (e i) = 0 := by
    rw [hk, pow_add d, levelFourDifference_pow_cap, zero_mul]
  apply List.prod_eq_zero
  exact List.mem_ofFn.mpr ⟨i, hz⟩

private theorem groupPower_mem_span_differencePowers {H : Type*} [_root_.Group H]
    (g : H) {m : ℕ} (e : Fin m) :
    MonoidAlgebra.of Bit H (g ^ e.val) ∈
      Submodule.span Bit (Set.range fun j : Fin m => augmentationDifference g ^ j.val) := by
  let d := augmentationDifference g
  let S := Submodule.span Bit (Set.range fun j : Fin m => d ^ j.val)
  have hunit : MonoidAlgebra.of Bit H g = d + 1 := by
    change MonoidAlgebra.of Bit H g = augmentationDifference g + 1
    rw [augmentationDifference, sub_add_cancel]
  change MonoidAlgebra.of Bit H (g ^ e.val) ∈ S
  rw [map_pow, hunit, (Commute.one_right d).add_pow]
  apply S.sum_mem
  intro k hk
  rw [one_pow, mul_one, ← nsmul_eq_mul']
  exact S.nsmul_mem (Submodule.subset_span ⟨⟨k, (Finset.mem_range.mp hk).trans_le e.isLt⟩, rfl⟩) _

private theorem orderedProd_mem_span {H : Type*} [_root_.Group H] {n m : ℕ}
    (u : Fin n → Fin m → MonoidAlgebra Bit H) (x : Fin n → MonoidAlgebra Bit H)
    (hx : ∀ i, x i ∈ Submodule.span Bit (Set.range (u i))) :
    (List.ofFn x).prod ∈ Submodule.span Bit
      (Set.range fun e : Fin n → Fin m => (List.ofFn fun i => u i (e i)).prod) := by
  induction n with
  | zero =>
    exact Submodule.subset_span ⟨Fin.elim0, by simp⟩
  | succ n ih =>
    let S := Submodule.span Bit
      (Set.range fun e : Fin (n + 1) → Fin m => (List.ofFn fun i => u i (e i)).prod)
    have htail := ih (fun i j => u i.succ j) (fun i => x i.succ) (fun i => hx i.succ)
    rw [List.ofFn_succ, List.prod_cons]
    change x 0 * (List.ofFn fun i : Fin n => x i.succ).prod ∈ S
    refine Submodule.span_induction₂ (p := fun a b _ _ => a * b ∈ S) ?_ ?_ ?_ ?_ ?_ ?_ ?_ (hx 0) htail
    · rintro _ _ ⟨e₀, rfl⟩ ⟨tail, rfl⟩
      apply Submodule.subset_span
      let e : Fin (n + 1) → Fin m := Fin.cons e₀ tail
      refine ⟨e, ?_⟩
      change (List.ofFn fun i => u i (e i)).prod =
        u 0 e₀ * (List.ofFn fun i : Fin n => u i.succ (tail i)).prod
      rw [List.ofFn_succ, List.prod_cons]
      simp only [e, Fin.cons_zero, Fin.cons_succ]
    · intro _ _
      rw [zero_mul]
      exact S.zero_mem
    · intro _ _
      rw [mul_zero]
      exact S.zero_mem
    · intro a b c _ _ _ ha hb
      rw [add_mul]
      exact S.add_mem ha hb
    · intro a b c _ _ _ hb hc
      rw [mul_add]
      exact S.add_mem hb hc
    · intro c a b _ _ h
      rw [smul_mul_assoc]
      exact S.smul_mem c h
    · intro c a b _ _ h
      rw [mul_smul_comm]
      exact S.smul_mem c h

private theorem span_levelFourMonomials (t : ℕ) :
    ⊤ ≤ Submodule.span Bit
      (Set.range fun e : LevelFourExponents I t => levelFourMonomial I t (fun i => (e i).val)) := by
  intro x hx
  clear hx
  let S := Submodule.span Bit
    (Set.range fun e : LevelFourExponents I t => levelFourMonomial I t (fun i => (e i).val))
  change x ∈ S
  induction x using MonoidAlgebra.induction_on with
  | of g =>
    obtain ⟨e, rfl⟩ := levelFourAddress_surjective I t g
    change MonoidAlgebra.of Bit (LevelFour I t) (levelFourAddress I t e) ∈ S
    rw [levelFourAddress, map_list_prod, List.map_ofFn]
    exact orderedProd_mem_span
      (fun i j => augmentationDifference (levelFourGen I i t) ^ (j : Fin (2 ^ t)).val)
      (fun i => MonoidAlgebra.of Bit (LevelFour I t) (levelFourGen I i t ^ (e i).val))
      (fun i => groupPower_mem_span_differencePowers (levelFourGen I i t) (e i))
  | add a b ha hb => exact S.add_mem ha hb
  | smul c a ha => exact S.smul_mem c ha

/-- The ordered augmentation monomials with each exponent below
`2^t` form a basis of the finite group algebra. -/
def levelFourMonomialBasis (N t : ℕ) :
    Module.Basis (LevelFourExponents (Fin (N + 1)) t) Bit
      (MonoidAlgebra Bit (LevelFour (Fin (N + 1)) t)) := by
  classical
  let G := LevelFour (Fin (N + 1)) t
  let _ : Fintype G := Fintype.ofFinite _
  apply basisOfTopLeSpanOfCardEqFinrank
    (fun e : LevelFourExponents (Fin (N + 1)) t =>
      levelFourMonomial (Fin (N + 1)) t (fun i => (e i).val))
    (span_levelFourMonomials (Fin (N + 1)) t)
  rw [Module.finrank_eq_card_basis (MonoidAlgebra.basis G Bit),
    ← Nat.card_eq_fintype_card (α := G)]
  change _ = Nat.card (LevelFour (Fin (N + 1)) t)
  rw [card_levelFour]
  simp only [LevelFourExponents, LevelFourIndex, Fintype.card_fun, Fintype.card_fin,
    finrank_traceZero, ← pow_mul, Nat.mul_comm]

@[simp] theorem levelFourMonomialBasis_apply (N t : ℕ) (e : LevelFourExponents (Fin (N + 1)) t) :
    levelFourMonomialBasis N t e = levelFourMonomial (Fin (N + 1)) t (fun i => (e i).val) := by
  simp only [levelFourMonomialBasis, coe_basisOfTopLeSpanOfCardEqFinrank]

end

end QLDPCEncoding.CongruenceSeed
