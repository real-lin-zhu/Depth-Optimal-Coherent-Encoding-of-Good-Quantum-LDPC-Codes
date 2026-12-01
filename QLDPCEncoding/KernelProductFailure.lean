import QLDPCEncoding.LightProductKernelProbability
import QLDPCEncoding.SparseKernelProbability

/-!
# Combining the random kernel-code estimates

The deterministic line decomposition uses two distance estimates,
two sparse intersection estimates, and one estimate for large-rank
words of small weight. Their failure masses add.
-/

namespace QLDPCEncoding

open QEC.Coding QEC.Coding.QuantumTanner

noncomputable section

variable {A C D : Type} [Fintype A] [Fintype C] [Fintype D]

/-- The finite Gilbert--Varshamov estimate for a binary check kernel. -/
theorem finiteUniformMass_not_kernelDistance_le (w : ℕ) :
    finiteUniformMass (Matrix C A Bit)
      (fun H => ¬ HasMinimumDistanceAtLeast (parityCheckKernelCode H.mulVecLin) (w + 1)) ≤
        (Nat.card {x : Bits A // HammingWeight x ≤ w} : ℝ) / 2 ^ Fintype.card C := by
  classical
  let Bad := fun H : Matrix C A Bit =>
    ∃ x : Bits A, x ≠ 0 ∧ HammingWeight x < w + 1 ∧ H.mulVec x = 0
  have hcover (H : Matrix C A Bit)
      (hH : ¬ HasMinimumDistanceAtLeast (parityCheckKernelCode H.mulVecLin) (w + 1)) : Bad H := by
    by_contra hbad
    apply hH
    intro x hx hne
    by_contra hweight
    exact hbad ⟨x, hne, Nat.lt_of_not_ge hweight, hx⟩
  have hcount : Nat.card {H : Matrix C A Bit // Bad H} * 2 ^ Fintype.card C ≤
      Nat.card {x : Bits A // HammingWeight x < w + 1} * Nat.card (Matrix C A Bit) := by
    simpa only [Nat.card_eq_fintype_card (α := Bit), ZMod.card, Bad,
      QEC.Coding.ProductExpansion.badChecksForDistance] using
      QEC.Coding.ProductExpansion.card_badChecksForDistance_mul_field_pow_rows_le (F := Bit) (W := A) (R := C) (w + 1)
  let e : {x : Bits A // HammingWeight x < w + 1} ≃ {x : Bits A // HammingWeight x ≤ w} :=
    Equiv.subtypeEquivRight fun _ => Nat.lt_succ_iff
  rw [Nat.card_congr e] at hcount
  exact (finiteUniformMass_mono hcover).trans (by
    simpa only [Nat.cast_pow, Nat.cast_ofNat] using
      finiteUniformMass_le_div_of_card_mul_le (p := Bad) (by positivity) hcount)

private theorem finiteUniformMass_or_five_le {Ω : Type*} [Finite Ω]
    (p q r s t : Ω → Prop) (delta : ℝ)
    (hp : finiteUniformMass Ω p ≤ delta) (hq : finiteUniformMass Ω q ≤ delta)
    (hr : finiteUniformMass Ω r ≤ delta) (hs : finiteUniformMass Ω s ≤ delta)
    (ht : finiteUniformMass Ω t ≤ delta) :
    finiteUniformMass Ω (fun x => p x ∨ q x ∨ r x ∨ s x ∨ t x) ≤ 5 * delta := by
  have hst := (finiteUniformMass_or_le s t).trans (add_le_add hs ht)
  have hrst := (finiteUniformMass_or_le r (fun x => s x ∨ t x)).trans (add_le_add hr hst)
  have hqrst := (finiteUniformMass_or_le q (fun x => r x ∨ s x ∨ t x)).trans (add_le_add hq hrst)
  have hpqrst := (finiteUniformMass_or_le p (fun x => q x ∨ r x ∨ s x ∨ t x)).trans (add_le_add hp hqrst)
  exact hpqrst.trans_eq (by ring)

private theorem equalLength_productExpansion_of_tests (P : Matrix C A Bit) (Q : Matrix D A Bit)
    (w W k : ℕ) (lineWeight : ℝ)
    (hpos : 0 ≤ lineWeight)
    (hLine : 2 * lineWeight ≤ (w + 1 : ℕ))
    (hPuncture : lineWeight * ((Fintype.card A : ℝ) + Fintype.card A) ≤ ((w + 1) * (w + 1) : ℕ))
    (hLight : lineWeight * ((Fintype.card A : ℝ) + Fintype.card A) ≤ (W + 1 : ℕ))
    (hdP : HasMinimumDistanceAtLeast (parityCheckKernelCode P.mulVecLin) (2 * w + 1))
    (hdQ : HasMinimumDistanceAtLeast (parityCheckKernelCode Q.mulVecLin) (2 * w + 1))
    (hsP : HasSparseIntersectionGap P.mulVecLin.ker (2 * w) k)
    (hsQ : HasSparseIntersectionGap Q.mulVecLin.ker (2 * w) k)
    (hR : HasLightProductKernelRankBound P Q W k) :
    Tanner.HasProductExpansion (parityCheckKernelCode P.mulVecLin) (parityCheckKernelCode Q.mulVecLin) lineWeight := by
  have hw : w < 2 * w + 1 := by omega
  have hsP' : HasSparseIntersectionGap P.mulVecLin.ker (w + w) k := two_mul w ▸ hsP
  have hsQ' : HasSparseIntersectionGap Q.mulVecLin.ker (w + w) k := two_mul w ▸ hsQ
  refine Tanner.hasProductExpansion_of_light_rank_and_sparse_intersections P Q lineWeight hpos
    (2 * w + 1) (2 * w + 1) w w w w k hdP hdQ hw hw hLine hLine hPuncture hPuncture hsP' hsQ' ?_
  intro X hx hweight
  have hsmall : HammingWeight (Tanner.matrixWord X) < W + 1 := by exact_mod_cast hweight.trans_le hLight
  exact hR X hx (Nat.lt_succ_iff.mp hsmall)

set_option maxHeartbeats 800000 in
/-- Equal coordinate lengths allow a common line cutoff and a common
probability cap for the five tests. -/
theorem finiteUniformMass_not_kernelProductExpansion_le (w W k : ℕ) (lineWeight delta : ℝ)
    (hpos : 0 ≤ lineWeight)
    (hLine : 2 * lineWeight ≤ (w + 1 : ℕ))
    (hPuncture : lineWeight * ((Fintype.card A : ℝ) + Fintype.card A) ≤ ((w + 1) * (w + 1) : ℕ))
    (hLight : lineWeight * ((Fintype.card A : ℝ) + Fintype.card A) ≤ (W + 1 : ℕ))
    (hDA : finiteUniformMass (Matrix C A Bit)
      (fun H => ¬ HasMinimumDistanceAtLeast (parityCheckKernelCode H.mulVecLin) (2 * w + 1)) ≤ delta)
    (hDB : finiteUniformMass (Matrix D A Bit)
      (fun H => ¬ HasMinimumDistanceAtLeast (parityCheckKernelCode H.mulVecLin) (2 * w + 1)) ≤ delta)
    (hSA : finiteUniformMass (Matrix C A Bit)
      (fun H => ¬ HasSparseIntersectionGap H.mulVecLin.ker (2 * w) k) ≤ delta)
    (hSB : finiteUniformMass (Matrix D A Bit)
      (fun H => ¬ HasSparseIntersectionGap H.mulVecLin.ker (2 * w) k) ≤ delta)
    (hRank : finiteUniformMass (Matrix C A Bit × Matrix D A Bit)
      (fun p => ¬ HasLightProductKernelRankBound p.1 p.2 W k) ≤ delta) :
    finiteUniformMass (Matrix C A Bit × Matrix D A Bit)
      (fun p => ¬ Tanner.HasProductExpansion (parityCheckKernelCode p.1.mulVecLin)
        (parityCheckKernelCode p.2.mulVecLin) lineWeight) ≤ 5 * delta := by
  let Ω := Matrix C A Bit × Matrix D A Bit
  let distanceA (p : Ω) : Prop := ¬ HasMinimumDistanceAtLeast (parityCheckKernelCode p.1.mulVecLin) (2 * w + 1)
  let distanceB (p : Ω) : Prop := ¬ HasMinimumDistanceAtLeast (parityCheckKernelCode p.2.mulVecLin) (2 * w + 1)
  let sparseA (p : Ω) : Prop := ¬ HasSparseIntersectionGap p.1.mulVecLin.ker (2 * w) k
  let sparseB (p : Ω) : Prop := ¬ HasSparseIntersectionGap p.2.mulVecLin.ker (2 * w) k
  let rank (p : Ω) : Prop := ¬ HasLightProductKernelRankBound p.1 p.2 W k
  have hcover (p : Ω) (h : ¬ Tanner.HasProductExpansion (parityCheckKernelCode p.1.mulVecLin)
      (parityCheckKernelCode p.2.mulVecLin) lineWeight) :
      distanceA p ∨ distanceB p ∨ sparseA p ∨ sparseB p ∨ rank p := by
    by_contra hn
    have hdA : HasMinimumDistanceAtLeast (parityCheckKernelCode p.1.mulVecLin) (2 * w + 1) :=
      not_not.mp (fun hd : distanceA p => hn (.inl hd))
    have hdB : HasMinimumDistanceAtLeast (parityCheckKernelCode p.2.mulVecLin) (2 * w + 1) :=
      not_not.mp (fun hd : distanceB p => hn (.inr (.inl hd)))
    have hsA : HasSparseIntersectionGap p.1.mulVecLin.ker (2 * w) k :=
      not_not.mp (fun hs : sparseA p => hn (.inr (.inr (.inl hs))))
    have hsB : HasSparseIntersectionGap p.2.mulVecLin.ker (2 * w) k :=
      not_not.mp (fun hs : sparseB p => hn (.inr (.inr (.inr (.inl hs)))))
    have hR : HasLightProductKernelRankBound p.1 p.2 W k :=
      not_not.mp (fun hr : rank p => hn (.inr (.inr (.inr (.inr hr)))))
    exact h (equalLength_productExpansion_of_tests p.1 p.2 w W k lineWeight hpos hLine hPuncture hLight hdA hdB hsA hsB hR)
  have hdA : finiteUniformMass Ω distanceA ≤ delta :=
    (finiteUniformMass_fst (V := Matrix D A Bit)
      (fun H : Matrix C A Bit => ¬ HasMinimumDistanceAtLeast (parityCheckKernelCode H.mulVecLin) (2 * w + 1))).trans_le hDA
  have hdB : finiteUniformMass Ω distanceB ≤ delta :=
    (finiteUniformMass_snd (U := Matrix C A Bit)
      (fun H : Matrix D A Bit => ¬ HasMinimumDistanceAtLeast (parityCheckKernelCode H.mulVecLin) (2 * w + 1))).trans_le hDB
  have hsA : finiteUniformMass Ω sparseA ≤ delta :=
    (finiteUniformMass_fst (V := Matrix D A Bit)
      (fun H : Matrix C A Bit => ¬ HasSparseIntersectionGap H.mulVecLin.ker (2 * w) k)).trans_le hSA
  have hsB : finiteUniformMass Ω sparseB ≤ delta :=
    (finiteUniformMass_snd (U := Matrix C A Bit)
      (fun H : Matrix D A Bit => ¬ HasSparseIntersectionGap H.mulVecLin.ker (2 * w) k)).trans_le hSB
  exact (finiteUniformMass_mono hcover).trans
    (finiteUniformMass_or_five_le distanceA distanceB sparseA sparseB rank delta hdA hdB hsA hsB hRank)

end

end QLDPCEncoding
