import QLDPCEncoding.PairedEndpointRank
import QEC.Coding.ExpanderCodes.ProductExpansionProbability

/-!
# Uniform rank failure on inverse-label pairs

The rank criterion on the summed columns reduces to the row-dependence
event for a uniform binary matrix. Lean-QECert's exact finite fibre
counts give the union bound over nonzero row combinations.
-/

namespace QLDPCEncoding

open scoped Matrix

noncomputable section

universe v

variable {C B : Type v} [Fintype C] [Fintype B]

private theorem exists_nonzero_transpose_kernel (M : Matrix C B Bit)
    (h : ¬ Function.Surjective M.mulVec) : ∃ a : Bits C, a ≠ 0 ∧ M.transpose.mulVec a = 0 := by
  classical
  have hinj : ¬ Function.Injective M.transpose.mulVecLin := by
    intro hi
    have hr : Module.finrank Bit M.mulVecLin.range = Module.finrank Bit (Bits C) :=
      (Matrix.rank_transpose M).symm.trans (LinearMap.finrank_range_of_inj hi)
    exact h (LinearMap.range_eq_top.mp (Submodule.eq_top_of_finrank_eq hr))
  obtain ⟨x, y, hxy, hne⟩ := Function.not_injective_iff.mp hinj
  refine ⟨x - y, sub_ne_zero.mpr hne, ?_⟩
  change M.transpose.mulVecLin (x - y) = 0
  rw [map_sub, hxy, sub_self]

omit [Fintype B] in
private theorem card_nonzero_binary_vectors :
    Nat.card {x : Bits C // x ≠ 0} = 2 ^ Fintype.card C - 1 := by
  classical
  let S := (Finset.univ : Finset (Bits C)).erase 0
  calc
    _ = S.card := by
      rw [Nat.card_eq_fintype_card]
      exact Fintype.card_of_subtype S (by simp [S])
    _ = _ := by
      simp only [S, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
        Bits, Fintype.card_fun, ZMod.card]

/-- The uniform count of deficient binary matrices is bounded by
one annihilator event per nonzero row combination. -/
theorem card_rank_deficient_mul_two_pow :
    Nat.card {M : Matrix C B Bit // ¬ Function.Surjective M.mulVec} * 2 ^ Fintype.card B ≤
      (2 ^ Fintype.card C - 1) * Nat.card (Matrix C B Bit) := by
  classical
  let Bad := {M : Matrix C B Bit // ¬ Function.Surjective M.mulVec}
  let A := {a : Bits C // a ≠ 0}
  let Witness := Σ a : A, {M : Matrix C B Bit // M.transpose.mulVec a.1 = 0}
  let encode (M : Bad) : Witness :=
    ⟨⟨Classical.choose (exists_nonzero_transpose_kernel M.1 M.2),
        (Classical.choose_spec (exists_nonzero_transpose_kernel M.1 M.2)).1⟩,
      ⟨M.1, (Classical.choose_spec (exists_nonzero_transpose_kernel M.1 M.2)).2⟩⟩
  have hinj : Function.Injective encode := fun _ _ h => Subtype.ext (congrArg (fun e => e.2.1) h)
  have hc := Nat.card_le_card_of_injective encode hinj
  have hFiber (a : A) :
      Nat.card {M : Matrix C B Bit // M.transpose.mulVec a.1 = 0} * 2 ^ Fintype.card B =
        Nat.card (Matrix C B Bit) := by
    simpa only [Nat.card_eq_fintype_card (α := Bit), ZMod.card] using
      (QEC.Coding.ProductExpansion.card_generatorFiber_mul_field_pow_length_eq_total
        (F := Bit) (W := B) (R := C) a.1 a.2 (0 : Bits B))
  have hW : Nat.card Witness * 2 ^ Fintype.card B = Nat.card A * Nat.card (Matrix C B Bit) := by
    rw [Nat.card_sigma, Finset.sum_mul]
    calc
      _ = ∑ _a : A, Nat.card (Matrix C B Bit) := Finset.sum_congr rfl fun a _ => hFiber a
      _ = _ := by simp [Nat.card_eq_fintype_card]
  change Nat.card Bad * 2 ^ Fintype.card B ≤ _
  exact (Nat.mul_le_mul_right _ hc).trans_eq (hW.trans (congrArg (· * Nat.card (Matrix C B Bit))
    (card_nonzero_binary_vectors (C := C))))

variable {G : Type*} [Group G]

private theorem card_bad_pairedEndpointStack (L : PairedLabels (Bool × B) G)
    (hσ : ∀ p, L.inverse p = (!p.1, p.2)) :
    Nat.card {F : Matrix C (Bool × B) Bit // ¬ Function.Surjective (augmentedEndpointStack L F).mulVec} =
      Nat.card {M : Matrix C B Bit // ¬ Function.Surjective M.mulVec} * Nat.card (Matrix C B Bit) := by
  let e := (pairedMatrixSumEquiv C B).subtypeEquiv
    (p := fun F => ¬ Function.Surjective (augmentedEndpointStack L F).mulVec)
    (q := fun p => ¬ Function.Surjective p.1.mulVec)
    (fun F => not_congr (augmentedEndpointStack_surjective_iff_pairedSum L hσ F))
  let f := Equiv.prodSubtypeFstEquivSubtypeProd
    (α := Matrix C B Bit) (β := Matrix C B Bit) (p := fun M => ¬ Function.Surjective M.mulVec)
  rw [Nat.card_congr (e.trans f), Nat.card_prod]

/-- The stacked test has the same uniform failure fraction as the
summed matrix on one index per inverse pair. -/
theorem pairedEndpointStack_failure_bound (L : PairedLabels (Bool × B) G)
    (hσ : ∀ p, L.inverse p = (!p.1, p.2)) :
    (Nat.card {F : Matrix C (Bool × B) Bit // ¬ Function.Surjective (augmentedEndpointStack L F).mulVec} : ℝ) /
        Nat.card (Matrix C (Bool × B) Bit) ≤
      ((2 ^ Fintype.card C - 1 : ℕ) : ℝ) / (2 : ℝ) ^ Fintype.card B := by
  have hc := card_rank_deficient_mul_two_pow (C := C) (B := B)
  have hAll : 0 < (Nat.card (Matrix C (Bool × B) Bit) : ℝ) := by exact_mod_cast Nat.card_pos
  apply (div_le_div_iff₀ hAll (by positivity)).mpr
  have hcard : Nat.card (Matrix C (Bool × B) Bit) =
      Nat.card (Matrix C B Bit) * Nat.card (Matrix C B Bit) :=
    (Nat.card_congr (pairedMatrixSumEquiv C B)).trans (Nat.card_prod _ _)
  have hn : Nat.card {F : Matrix C (Bool × B) Bit // ¬ Function.Surjective (augmentedEndpointStack L F).mulVec} *
      2 ^ Fintype.card B ≤ (2 ^ Fintype.card C - 1) * Nat.card (Matrix C (Bool × B) Bit) := by
    rw [card_bad_pairedEndpointStack L hσ, hcard]
    convert Nat.mul_le_mul_right (Nat.card (Matrix C B Bit)) hc using 1 <;> ring
  exact_mod_cast hn

/-- The sharper bound implies the two-term failure estimate at
degree twice the number of inverse-label pairs. -/
theorem pairedEndpointStack_manuscript_failure_bound (L : PairedLabels (Bool × B) G)
    (hσ : ∀ p, L.inverse p = (!p.1, p.2)) :
    (Nat.card {F : Matrix C (Bool × B) Bit // ¬ Function.Surjective (augmentedEndpointStack L F).mulVec} : ℝ) /
        Nat.card (Matrix C (Bool × B) Bit) ≤
      ((2 ^ Fintype.card C - 1 : ℕ) : ℝ) / (2 : ℝ) ^ Fintype.card B +
        ((2 ^ (2 * Fintype.card C) - 2 ^ Fintype.card C : ℕ) : ℝ) / (2 : ℝ) ^ (2 * Fintype.card B) :=
  (pairedEndpointStack_failure_bound L hσ).trans (le_add_of_nonneg_right (by positivity))

end

end QLDPCEncoding
