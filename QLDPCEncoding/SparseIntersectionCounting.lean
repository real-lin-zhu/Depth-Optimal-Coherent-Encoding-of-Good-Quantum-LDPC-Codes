import QLDPCEncoding.LocalProductRank
import QLDPCEncoding.MatrixRestrictionCounts

/-!
# Counting sparse subspaces and their intersections

A sparsely spanned space admits a basis in the same Hamming ball.
For each fixed space, large intersection with a random kernel is an
event of small rank for the check restricted to that space.
-/

namespace QLDPCEncoding

open QEC.Coding

noncomputable section

variable {A C : Type*} [Fintype A] [Fintype C]

/-- The sparse subspaces of dimension `v` can be counted by ordered
length-`v` lists of words in the same Hamming ball. -/
theorem card_sparse_subspaces_le (weight v : ℕ) :
    Nat.card {U : Submodule Bit (Bits A) // IsSpannedByLowWeight U weight ∧ Module.finrank Bit U = v} ≤
      (Nat.card {x : Bits A // HammingWeight x ≤ weight}) ^ v := by
  classical
  let Low := {x : Bits A // HammingWeight x ≤ weight}
  let Space := {U : Submodule Bit (Bits A) // IsSpannedByLowWeight U weight ∧ Module.finrank Bit U = v}
  have hbasis (U : Space) : ∃ f : Fin v → Low, Submodule.span Bit (Set.range (Subtype.val ∘ f)) = U.1 := by
    let G := {x : Bits A // x ∈ U.1 ∧ HammingWeight x ≤ weight}
    obtain ⟨κ, p, hp, hspan, hlin⟩ := exists_linearIndependent' Bit (Subtype.val : G → Bits A)
    let : Finite κ := Finite.of_injective p hp
    let : Fintype κ := Fintype.ofFinite κ
    have hg : Set.range (Subtype.val : G → Bits A) = {x | x ∈ U.1 ∧ HammingWeight x ≤ weight} := by
      ext x
      constructor
      · rintro ⟨y, rfl⟩
        exact y.2
      · intro hx
        exact ⟨⟨x, hx⟩, rfl⟩
    have hu : Submodule.span Bit (Set.range (Subtype.val ∘ p)) = U.1 := by
      rw [hspan, hg]
      exact U.2.1.symm
    have hv : Fintype.card κ = v := by
      rw [← finrank_span_eq_card hlin, hu, U.2.2]
    let e := Fintype.equivFinOfCardEq hv
    let f (i : Fin v) : Low := ⟨(p (e.symm i)).1, (p (e.symm i)).2.2⟩
    refine ⟨f, ?_⟩
    have hRange : Set.range (Subtype.val ∘ f) = Set.range (Subtype.val ∘ p) := by
      ext x
      constructor
      · rintro ⟨i, rfl⟩
        exact ⟨e.symm i, rfl⟩
      · rintro ⟨j, rfl⟩
        refine ⟨e j, ?_⟩
        change (p (e.symm (e j))).1 = (p j).1
        rw [e.symm_apply_apply]
    rw [hRange, hu]
  let enc (U : Space) := Classical.choose (hbasis U)
  have hinj : Function.Injective enc := by
    intro U V h
    have hu := Classical.choose_spec (hbasis U)
    have hv := Classical.choose_spec (hbasis V)
    change Submodule.span Bit (Set.range (Subtype.val ∘ enc U)) = U.1 at hu
    change Submodule.span Bit (Set.range (Subtype.val ∘ enc V)) = V.1 at hv
    rw [h] at hu
    exact Subtype.ext (hu.symm.trans hv)
  have h := Nat.card_le_card_of_injective enc hinj
  rwa [Nat.card_fun, Nat.card_eq_fintype_card (α := Fin v), Fintype.card_fin] at h

/-- At least half-dimensional intersection with a fixed space is
exactly the corresponding low-rank event after restriction. -/
theorem card_large_kernel_intersection_exact (U : Submodule Bit (Bits A)) :
    let v := Module.finrank Bit U
    Nat.card {H : Matrix C A Bit // v ≤ 2 * Module.finrank Bit (U ⊓ H.mulVecLin.ker : Submodule Bit (Bits A))} *
        Nat.card (Matrix C (Fin v) Bit) =
      Nat.card {J : Matrix C (Fin v) Bit // J.rank ≤ v / 2} * Nat.card (Matrix C A Bit) := by
  classical
  let v := Module.finrank Bit U
  obtain ⟨V, hVinj, hV⟩ := exists_matrix_range_eq U
  have hiff (H : Matrix C A Bit) : v ≤ 2 * Module.finrank Bit (U ⊓ H.mulVecLin.ker : Submodule Bit (Bits A)) ↔
      (H * V).rank ≤ v / 2 := by
    have hRange : (H * V).mulVecLin.range = (H.mulVecLin.comp U.subtype).range := by
      rw [Matrix.mulVecLin_mul, LinearMap.range_comp, LinearMap.range_comp, Submodule.range_subtype, hV]
    have h := finrank_restriction_add_finrank_inf_ker H.mulVecLin U
    rw [← hRange] at h
    let d := Module.finrank Bit (U ⊓ H.mulVecLin.ker : Submodule Bit (Bits A))
    let q := (H * V).rank
    change q + d = v at h
    change v ≤ 2 * d ↔ q ≤ v / 2
    rw [Nat.le_div_iff_mul_le (by decide : 0 < 2)]
    omega
  let e := Equiv.subtypeEquivRight hiff
  dsimp only
  rw [Nat.card_congr e]
  exact card_rightMultiply_pullback_mul V hVinj (fun J => J.rank ≤ v / 2)

/-- A fixed space has a rank-codimension penalty for intersection of
at least half its dimension with a uniform check kernel. -/
theorem card_large_kernel_intersection_mul_codimension (U : Submodule Bit (Bits A))
    (h : Module.finrank Bit U / 2 ≤ Fintype.card C) :
    let v := Module.finrank Bit U
    Nat.card {H : Matrix C A Bit // v ≤ 2 * Module.finrank Bit (U ⊓ H.mulVecLin.ker : Submodule Bit (Bits A))} *
        2 ^ ((Fintype.card C - v / 2) * (v - v / 2)) ≤
      ((v / 2 + 1) * 2 ^ v) * Nat.card (Matrix C A Bit) := by
  let v := Module.finrank Bit U
  let N := Nat.card {H : Matrix C A Bit // v ≤ 2 * Module.finrank Bit (U ⊓ H.mulVecLin.ker : Submodule Bit (Bits A))}
  let T := Nat.card (Matrix C (Fin v) Bit)
  let P := Nat.card (Matrix C A Bit)
  let L := Nat.card {J : Matrix C (Fin v) Bit // J.rank ≤ v / 2}
  let scale := 2 ^ ((Fintype.card C - v / 2) * (v - v / 2))
  let count := (v / 2 + 1) * 2 ^ v
  have he : N * T = L * P := card_large_kernel_intersection_exact U
  have hb : L * scale ≤ count * T := by
    have hv : v / 2 ≤ Fintype.card (Fin v) := by simpa only [Fintype.card_fin] using Nat.div_le_self v 2
    simpa only [Fintype.card_fin] using card_binary_matrices_rank_le_mul_codimension (A := C) (v / 2) h hv
  change N * scale ≤ count * P
  have hT : 0 < T := Nat.card_pos
  refine Nat.le_of_mul_le_mul_right ?_ hT
  calc
    (N * scale) * T = (N * T) * scale := by ring
    _ = (L * scale) * P := by rw [he]; ring
    _ ≤ (count * T) * P := Nat.mul_le_mul_right _ hb
    _ = (count * P) * T := by ring

end

end QLDPCEncoding
