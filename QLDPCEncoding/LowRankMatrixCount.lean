import QLDPCEncoding.Algebra
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# Counting matrices of a fixed rank

A rank-sized subset of columns can generate the entire matrix. The
other columns are determined by their coefficients in those selected
columns, giving an upper bound with exponent `r (m + n - r)`.
-/

namespace QLDPCEncoding

noncomputable section

variable {A B : Type*} [Fintype A] [Fintype B]

private abbrev RankMatrixCode (A B : Type*) (r : ℕ) :=
  Σ S : {s : Finset B // s.card = r},
    Matrix A (↥S.1) Bit × Matrix (↥S.1) {b : B // b ∉ S.1} Bit

private def decodeRankMatrix {r : ℕ} (d : RankMatrixCode A B r) : Matrix A B Bit := by
  classical
  exact Matrix.of fun i j =>
    if h : j ∈ d.1.1 then d.2.1 i ⟨j, h⟩
    else ∑ s : ↥d.1.1, d.2.1 i s * d.2.2 s ⟨j, h⟩

omit [Fintype A] in
private theorem exists_rankMatrixCode (M : Matrix A B Bit) :
    ∃ d : RankMatrixCode A B M.rank, decodeRankMatrix d = M := by
  classical
  obtain ⟨κ, p, hp, hspan, hlin⟩ := exists_linearIndependent' Bit M.col
  let : Finite κ := Finite.of_injective p hp
  let : Fintype κ := Fintype.ofFinite κ
  let S := (Finset.univ : Finset κ).image p
  have hS : S.card = M.rank := by
    have hr := finrank_span_eq_card hlin
    rw [hspan, ← Matrix.range_mulVecLin] at hr
    rw [show S = Finset.univ.image p from rfl, Finset.card_image_of_injective _ hp, Finset.card_univ]
    exact hr.symm
  have hrange : Set.range (fun s : ↥S => M.col s.1) = Set.range (M.col ∘ p) := by
    ext v
    constructor
    · rintro ⟨j, rfl⟩
      obtain ⟨k, _, hk⟩ := Finset.mem_image.mp j.2
      exact ⟨k, congrArg M.col hk⟩
    · rintro ⟨k, rfl⟩
      exact ⟨⟨p k, Finset.mem_image_of_mem _ (Finset.mem_univ k)⟩, rfl⟩
  have hcoef (j : {b : B // b ∉ S}) : ∃ a : ↥S → Bit, (∑ s : ↥S, a s • M.col s.1) = M.col j.1 := by
    apply (Submodule.mem_span_range_iff_exists_fun Bit).mp
    rw [hrange, hspan]
    exact Submodule.subset_span ⟨j.1, rfl⟩
  choose a ha using hcoef
  refine ⟨⟨⟨S, hS⟩, Matrix.of (fun i j => M i j.1), Matrix.of (fun s j => a j s)⟩, ?_⟩
  apply Matrix.ext
  intro i j
  change (if h : j ∈ S then M i j else ∑ s : ↥S, M i s.1 * a ⟨j, h⟩ s) = M i j
  split
  · rfl
  · rename_i hj
    have hi := congrFun (ha ⟨j, hj⟩) i
    simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.col_apply, mul_comm] using hi

/-- Uniform sample-space size for binary matrices. -/
theorem natCard_binaryMatrix (A B : Type*) [Fintype A] [Fintype B] :
    Nat.card (Matrix A B Bit) = 2 ^ (Fintype.card A * Fintype.card B) := by
  change Nat.card (A → B → Bit) = _
  rw [Nat.card_fun, Nat.card_fun, ← pow_mul]
  simp only [Nat.card_eq_fintype_card, ZMod.card, Nat.mul_comm]

private theorem natCard_rankMatrixCode (r : ℕ) :
    Nat.card (RankMatrixCode A B r) =
      (Fintype.card B).choose r * 2 ^ (r * (Fintype.card A + Fintype.card B - r)) := by
  classical
  let Sets := {S : Finset B // S.card = r}
  have hF (S : Sets) :
      Nat.card (Matrix A (↥S.1) Bit × Matrix (↥S.1) {b : B // b ∉ S.1} Bit) =
        2 ^ (r * (Fintype.card A + Fintype.card B - r)) := by
    have hComplement : Fintype.card {b : B // b ∉ S.1} = Fintype.card B - r := by
      rw [Fintype.card_subtype_compl, Fintype.card_coe, S.2]
    have hr : r ≤ Fintype.card B := S.2 ▸ Finset.card_le_univ S.1
    rw [Nat.card_prod, natCard_binaryMatrix, natCard_binaryMatrix, Fintype.card_coe, hComplement, S.2, ← pow_add]
    have hsub : Fintype.card A + Fintype.card B - r = Fintype.card A + (Fintype.card B - r) := by omega
    rw [hsub]
    ring
  change Nat.card (Σ S : Sets, _) = _
  rw [Nat.card_sigma]
  calc
    _ = ∑ _S : Sets, 2 ^ (r * (Fintype.card A + Fintype.card B - r)) :=
      Finset.sum_congr rfl fun S _ => hF S
    _ = _ := by
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Sets, Fintype.card_finset_len, Nat.cast_id]

/-- A rank-`r` binary matrix can be counted by a choice of `r` columns,
their entries, and the coefficients for the other columns. -/
theorem card_binary_matrices_rank_eq_le (r : ℕ) :
    Nat.card {M : Matrix A B Bit // M.rank = r} ≤
      (Fintype.card B).choose r * 2 ^ (r * (Fintype.card A + Fintype.card B - r)) := by
  let E := {M : Matrix A B Bit // M.rank = r}
  have hcode (M : E) : ∃ d : RankMatrixCode A B r, decodeRankMatrix d = M.1 := by
    exact (congrArg (fun k : ℕ => ∃ d : RankMatrixCode A B k, decodeRankMatrix d = M.1) M.2).mp
      (exists_rankMatrixCode M.1)
  let enc (M : E) := Classical.choose (hcode M)
  have hDecode (M : E) : decodeRankMatrix (enc M) = M.1 := Classical.choose_spec (hcode M)
  have hinj : Function.Injective enc := by
    intro M N h
    exact Subtype.ext ((hDecode M).symm.trans ((congrArg decodeRankMatrix h).trans (hDecode N)))
  exact (Nat.card_le_card_of_injective enc hinj).trans_eq (natCard_rankMatrixCode r)

/-- Partitioning by the actual rank gives the corresponding count
for an upper bound on rank. -/
theorem card_binary_matrices_rank_le (k : ℕ) :
    Nat.card {M : Matrix A B Bit // M.rank ≤ k} ≤
      ∑ r : Fin (k + 1), (Fintype.card B).choose r.val *
        2 ^ (r.val * (Fintype.card A + Fintype.card B - r.val)) := by
  let e : {M : Matrix A B Bit // M.rank ≤ k} ≃
      (Σ r : Fin (k + 1), {M : Matrix A B Bit // M.rank = r.val}) :=
    { toFun := fun M => ⟨⟨M.1.rank, Nat.lt_succ_of_le M.2⟩, ⟨M.1, rfl⟩⟩
      invFun := fun q => ⟨q.2.1, q.2.2.symm ▸ (Nat.le_of_lt_succ q.1.isLt)⟩
      left_inv := fun _ => rfl
      right_inv := by
        rintro ⟨⟨j, hj⟩, ⟨M, hM⟩⟩
        change M.rank = j at hM
        subst j
        rfl }
  rw [Nat.card_congr e, Nat.card_sigma]
  exact Finset.sum_le_sum fun r _ => card_binary_matrices_rank_eq_le r.val

private theorem rank_codimension_exponent {m n r k : ℕ} (hr : r ≤ k) (hm : k ≤ m) (hn : k ≤ n) :
    r * (m + n - r) + (m - k) * (n - k) ≤ m * n := by
  have hrm := hr.trans hm
  have hrn := hr.trans hn
  have hsum : m + n - r = (m - r) + (n - r) + r := by omega
  calc
    _ ≤ r * (m + n - r) + (m - r) * (n - r) :=
      Nat.add_le_add_left (Nat.mul_le_mul (Nat.sub_le_sub_left hr _) (Nat.sub_le_sub_left hr _)) _
    _ = ((m - r) + r) * ((n - r) + r) := by rw [hsum]; ring
    _ = _ := by rw [Nat.sub_add_cancel hrm, Nat.sub_add_cancel hrn]

/-- A uniform matrix has a codimension penalty for rank at most `k`,
up to a factor accounting for the selected columns and the rank sum. -/
theorem card_binary_matrices_rank_le_mul_codimension (k : ℕ)
    (hA : k ≤ Fintype.card A) (hB : k ≤ Fintype.card B) :
    Nat.card {M : Matrix A B Bit // M.rank ≤ k} * 2 ^ ((Fintype.card A - k) * (Fintype.card B - k)) ≤
      ((k + 1) * 2 ^ Fintype.card B) * Nat.card (Matrix A B Bit) := by
  let m := Fintype.card A
  let n := Fintype.card B
  let d := (m - k) * (n - k)
  rw [natCard_binaryMatrix]
  change Nat.card {M : Matrix A B Bit // M.rank ≤ k} * 2 ^ d ≤ ((k + 1) * 2 ^ n) * 2 ^ (m * n)
  calc
    _ ≤ (∑ r : Fin (k + 1), n.choose r.val * 2 ^ (r.val * (m + n - r.val))) * 2 ^ d :=
      Nat.mul_le_mul_right _ (card_binary_matrices_rank_le k)
    _ = ∑ r : Fin (k + 1), n.choose r.val * 2 ^ (r.val * (m + n - r.val) + d) := by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun r _ => by rw [pow_add, mul_assoc]
    _ ≤ ∑ _r : Fin (k + 1), 2 ^ n * 2 ^ (m * n) := by
      apply Finset.sum_le_sum
      intro r _
      exact Nat.mul_le_mul (Nat.choose_le_two_pow _ _)
        (Nat.pow_le_pow_right (by decide) (rank_codimension_exponent (Nat.le_of_lt_succ r.isLt) hA hB))
    _ = _ := by simp [Nat.mul_assoc]

end

end QLDPCEncoding
