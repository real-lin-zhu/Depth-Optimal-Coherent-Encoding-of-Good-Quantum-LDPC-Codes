import QLDPCEncoding.MatrixRestrictionCounts
import QEC.Coding.ExpanderCodes.ProductExpansionProbability

/-!
# Counting product-kernel membership of a fixed word

Split on the rank of the left syndrome. The low-rank branch uses
uniform restriction to the column space. In the other branch, the
right check has to annihilate a fixed syndrome of high rank.
-/

namespace QLDPCEncoding

noncomputable section

universe v
variable {A B C D : Type v} [Fintype A] [Fintype B] [Fintype C] [Fintype D]

private theorem card_fixed_productKernel_mul_le (X : Matrix A B Bit) (k : ℕ) :
    Nat.card {p : Matrix C A Bit × Matrix D B Bit // p.1 * X * p.2.transpose = 0} *
        2 ^ ((k + 1) * Fintype.card D) ≤
      Nat.card {H : Matrix C A Bit // (H * X).rank ≤ k} *
          (Nat.card (Matrix D B Bit) * 2 ^ ((k + 1) * Fintype.card D)) +
        Nat.card (Matrix C A Bit) * Nat.card (Matrix D B Bit) := by
  classical
  let L := Matrix C A Bit
  let R := Matrix D B Bit
  let T := 2 ^ ((k + 1) * Fintype.card D)
  let e : {p : L × R // p.1 * X * p.2.transpose = 0} ≃ (Σ H : L, {J : R // H * X * J.transpose = 0}) :=
    { toFun := fun p => ⟨p.1.1, ⟨p.1.2, p.2⟩⟩
      invFun := fun p => ⟨(p.1, p.2.1), p.2.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hfibre (H : L) : Nat.card {J : R // H * X * J.transpose = 0} * T ≤
      (if (H * X).rank ≤ k then Nat.card R * T else 0) + Nat.card R := by
    split
    · have h := Nat.card_le_card_of_injective
        (Subtype.val : {J : R // H * X * J.transpose = 0} → R) Subtype.val_injective
      exact (Nat.mul_le_mul_right _ h).trans (Nat.le_add_right _ _)
    · rename_i h
      rw [zero_add]
      have hpow : T ≤ 2 ^ ((H * X).rank * Fintype.card D) :=
        Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _ (Nat.lt_of_not_ge h))
      exact (Nat.mul_le_mul_left _ hpow).trans_eq (by
        simpa only [Nat.card_eq_fintype_card (α := Bit), ZMod.card] using
          QEC.Coding.ProductExpansion.card_leftProductKernel_mul_field_pow_rank_eq_total (R := D) (H * X))
  change Nat.card {p : L × R // p.1 * X * p.2.transpose = 0} * T ≤ _
  rw [Nat.card_congr e, Nat.card_sigma, Finset.sum_mul]
  refine (Finset.sum_le_sum (fun H _ => hfibre H)).trans_eq ?_
  rw [Finset.sum_add_distrib, ← Finset.sum_filter]
  have hsize : (Finset.univ.filter fun H : L => (H * X).rank ≤ k).card =
      Nat.card {H : L // (H * X).rank ≤ k} := by
    rw [Nat.card_eq_fintype_card]
    exact (Fintype.card_of_subtype _ (by simp)).symm
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Nat.cast_id, hsize,
    ← Nat.card_eq_fintype_card (α := L)]
  rfl

/-- The count for a fixed word, with the penalty for the high-rank
branch and the rank count for the low-rank branch. -/
theorem card_fixed_productKernel_bound (X : Matrix A B Bit) (k : ℕ) :
    Nat.card {p : Matrix C A Bit × Matrix D B Bit // p.1 * X * p.2.transpose = 0} *
        (2 ^ (Fintype.card C * X.rank) * 2 ^ ((k + 1) * Fintype.card D)) ≤
      (((∑ r : Fin (k + 1), X.rank.choose r.val *
        2 ^ (r.val * (Fintype.card C + X.rank - r.val))) * 2 ^ ((k + 1) * Fintype.card D)) +
        2 ^ (Fintype.card C * X.rank)) * Nat.card (Matrix C A Bit × Matrix D B Bit) := by
  let L := Nat.card (Matrix C A Bit)
  let R := Nat.card (Matrix D B Bit)
  let N := Nat.card {p : Matrix C A Bit × Matrix D B Bit // p.1 * X * p.2.transpose = 0}
  let Nlow := Nat.card {H : Matrix C A Bit // (H * X).rank ≤ k}
  let S := ∑ r : Fin (k + 1), X.rank.choose r.val * 2 ^ (r.val * (Fintype.card C + X.rank - r.val))
  let a := 2 ^ (Fintype.card C * X.rank)
  let b := 2 ^ ((k + 1) * Fintype.card D)
  have hl : Nlow * a ≤ S * L := card_mul_rank_le_bound X k
  have hn : N * b ≤ Nlow * (R * b) + L * R := card_fixed_productKernel_mul_le X k
  rw [Nat.card_prod]
  change N * (a * b) ≤ (S * b + a) * (L * R)
  calc
    _ = (N * b) * a := by ring
    _ ≤ (Nlow * (R * b) + L * R) * a := Nat.mul_le_mul_right _ hn
    _ = (Nlow * a) * (R * b) + a * (L * R) := by ring
    _ ≤ (S * L) * (R * b) + a * (L * R) := Nat.add_le_add_right (Nat.mul_le_mul_right _ hl) _
    _ = _ := by ring

/-- For a word and row counts of at least `2 * k`, both rank branches
pay a penalty of at least `2^(k*k)`. -/
theorem card_fixed_productKernel_mul_rank_square (X : Matrix A B Bit) (k : ℕ)
    (hC : 2 * k ≤ Fintype.card C) (hD : 2 * k ≤ Fintype.card D) (hX : 2 * k ≤ X.rank) :
    Nat.card {p : Matrix C A Bit × Matrix D B Bit // p.1 * X * p.2.transpose = 0} * 2 ^ (k * k) ≤
      ((k + 1) * 2 ^ Fintype.card B + 1) * Nat.card (Matrix C A Bit × Matrix D B Bit) := by
  let L := Nat.card (Matrix C A Bit)
  let R := Nat.card (Matrix D B Bit)
  let N := Nat.card {p : Matrix C A Bit × Matrix D B Bit // p.1 * X * p.2.transpose = 0}
  let Nlow := Nat.card {H : Matrix C A Bit // (H * X).rank ≤ k}
  let V := Nat.card (Matrix C (Fin X.rank) Bit)
  let Vlow := Nat.card {J : Matrix C (Fin X.rank) Bit // J.rank ≤ k}
  let m := (k + 1) * 2 ^ Fintype.card B
  let a := 2 ^ (k * k)
  let b := 2 ^ ((k + 1) * Fintype.card D)
  have hpenalty : k * k ≤ (Fintype.card C - k) * (X.rank - k) :=
    Nat.mul_le_mul (by omega) (by omega)
  have hab : a ≤ b := Nat.pow_le_pow_right (by decide)
    (Nat.mul_le_mul (Nat.le_succ _) (by omega))
  have he : Nlow * V = Vlow * L := by
    rw [show V = 2 ^ (Fintype.card C * X.rank) by simp only [V, natCard_binaryMatrix, Fintype.card_fin]]
    exact card_mul_rank_le_exact X k
  have hBase : Vlow * 2 ^ ((Fintype.card C - k) * (X.rank - k)) ≤
      ((k + 1) * 2 ^ X.rank) * V := by
    have hk : k ≤ Fintype.card (Fin X.rank) := by rw [Fintype.card_fin]; omega
    simpa only [Fintype.card_fin] using card_binary_matrices_rank_le_mul_codimension (A := C) k (by omega) hk
  have hV : Vlow * a ≤ m * V := by
    refine ((Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hpenalty)).trans hBase).trans ?_
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) X.rank_le_card_width))
  have hl : Nlow * a ≤ m * L := by
    have hpos : 0 < V := Nat.card_pos
    refine Nat.le_of_mul_le_mul_right ?_ hpos
    calc
      (Nlow * a) * V = (Nlow * V) * a := by ring
      _ = (Vlow * a) * L := by rw [he]; ring
      _ ≤ (m * V) * L := Nat.mul_le_mul_right _ hV
      _ = (m * L) * V := by ring
  have hn : N * b ≤ Nlow * (R * b) + L * R := card_fixed_productKernel_mul_le X k
  rw [Nat.card_prod]
  change N * a ≤ (m + 1) * (L * R)
  have hb : 0 < b := by positivity
  refine Nat.le_of_mul_le_mul_right ?_ hb
  calc
    (N * a) * b = (N * b) * a := by ring
    _ ≤ (Nlow * (R * b) + L * R) * a := Nat.mul_le_mul_right _ hn
    _ = (Nlow * a) * (R * b) + (L * R) * a := by ring
    _ ≤ (m * L) * (R * b) + (L * R) * b :=
      Nat.add_le_add (Nat.mul_le_mul_right _ hl) (Nat.mul_le_mul_left _ hab)
    _ = ((m + 1) * (L * R)) * b := by ring

end

end QLDPCEncoding
