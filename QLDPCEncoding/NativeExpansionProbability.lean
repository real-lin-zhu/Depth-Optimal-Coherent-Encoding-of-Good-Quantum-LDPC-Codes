import QLDPCEncoding.FullRankConditioning

/-!
# The two native local product-expansion tests

Conditioning on full row rank relates a row code to the kernel of an
independent check with the complementary row count. Apply that
identity to each sector and count the excluded rank failures.
-/

namespace QLDPCEncoding

open QEC.Coding

noncomputable section

variable {A C D : Type} [Fintype A] [Fintype C] [Fintype D]

private theorem finiteUniformMass_swap {U V : Type*} (p : V × U → Prop) :
    finiteUniformMass (U × V) (fun x => p (x.2, x.1)) = finiteUniformMass (V × U) p :=
  finiteUniformMass_equiv (Equiv.prodComm U V) p

private theorem finiteUniformMass_not_mixed_local_tests_le (expand : LinearCode Bit A → LinearCode Bit A → Prop)
    (delta : ℝ) (hcomp : Fintype.card C + Fintype.card D = Fintype.card A)
    (hdelta : delta ≤ 1 / 4)
    (hC : finiteUniformMass (Matrix C A Bit) (fun H => ¬ Function.Surjective H.mulVec) ≤ delta)
    (hD : finiteUniformMass (Matrix D A Bit) (fun H => ¬ Function.Surjective H.mulVec) ≤ delta)
    (hCD : finiteUniformMass (Matrix C A Bit × Matrix D A Bit)
      (fun p => ¬ expand (parityCheckKernelCode p.1.mulVecLin) (parityCheckKernelCode p.2.mulVecLin)) ≤ delta)
    (hDC : finiteUniformMass (Matrix D A Bit × Matrix C A Bit)
      (fun p => ¬ expand (parityCheckKernelCode p.1.mulVecLin) (parityCheckKernelCode p.2.mulVecLin)) ≤ delta) :
    finiteUniformMass (Matrix C A Bit × Matrix C A Bit)
      (fun p => ¬ (expand (parityCheckRowCode p.1.mulVecLin) (parityCheckKernelCode p.2.mulVecLin) ∧
        expand (parityCheckKernelCode p.1.mulVecLin) (parityCheckRowCode p.2.mulVecLin))) ≤ 6 * delta := by
  let X := Matrix C A Bit
  let Y := Matrix D A Bit
  let FC := FullRowRankMatrix C A
  let FD := FullRowRankMatrix D A
  let left (p : X × X) := ¬ expand (parityCheckRowCode p.1.mulVecLin) (parityCheckKernelCode p.2.mulVecLin)
  let right (p : X × X) := ¬ expand (parityCheckKernelCode p.1.mulVecLin) (parityCheckRowCode p.2.mulVecLin)
  let failed (p : X × X) := ¬ (expand (parityCheckRowCode p.1.mulVecLin) (parityCheckKernelCode p.2.mulVecLin) ∧
    expand (parityCheckKernelCode p.1.mulVecLin) (parityCheckRowCode p.2.mulVecLin))
  let cd (p : X × Y) := ¬ expand (parityCheckKernelCode p.1.mulVecLin) (parityCheckKernelCode p.2.mulVecLin)
  let dc (p : Y × X) := ¬ expand (parityCheckKernelCode p.1.mulVecLin) (parityCheckKernelCode p.2.mulVecLin)
  have hLeft : finiteUniformMass (FC × FC) (fun p => left (p.1.1, p.2.1)) ≤ 2 * delta := by
    calc
      _ = finiteUniformMass (FD × FC) (fun p => dc (p.1.1, p.2.1)) :=
        finiteUniformMass_fullRank_row_product_eq_kernel_product hcomp FC
          (fun U H => ¬ expand U (parityCheckKernelCode H.1.mulVecLin))
      _ ≤ _ := finiteUniformMass_fullRank_pair_le_of_bounds dc delta hdelta hD hC hDC
  have hRight : finiteUniformMass (FC × FC) (fun p => right (p.1.1, p.2.1)) ≤ 2 * delta := by
    calc
      _ = finiteUniformMass (FC × FC)
          (fun p => ¬ expand (parityCheckKernelCode p.2.1.mulVecLin) (parityCheckRowCode p.1.1.mulVecLin)) :=
        finiteUniformMass_swap (U := FC)
          (fun p : FC × FC => ¬ expand (parityCheckKernelCode p.2.1.mulVecLin) (parityCheckRowCode p.1.1.mulVecLin))
      _ = finiteUniformMass (FD × FC)
          (fun p => ¬ expand (parityCheckKernelCode p.2.1.mulVecLin) (parityCheckKernelCode p.1.1.mulVecLin)) :=
        finiteUniformMass_fullRank_row_product_eq_kernel_product hcomp FC
          (fun U H => ¬ expand (parityCheckKernelCode H.1.mulVecLin) U)
      _ = finiteUniformMass (FC × FD) (fun p => cd (p.1.1, p.2.1)) :=
        finiteUniformMass_swap (U := FD) (fun p : FC × FD => cd (p.1.1, p.2.1))
      _ ≤ _ := finiteUniformMass_fullRank_pair_le_of_bounds cd delta hdelta hC hD hCD
  have hfull : finiteUniformMass (FC × FC) (fun p => failed (p.1.1, p.2.1)) ≤ 4 * delta := by
    have hcover (p : FC × FC) (hp : failed (p.1.1, p.2.1)) : left (p.1.1, p.2.1) ∨ right (p.1.1, p.2.1) := by
      by_cases hl : expand (parityCheckRowCode p.1.1.mulVecLin) (parityCheckKernelCode p.2.1.mulVecLin)
      · exact Or.inr fun hr => hp ⟨hl, hr⟩
      · exact Or.inl hl
    exact (finiteUniformMass_mono hcover).trans ((finiteUniformMass_or_le _ _).trans
      ((add_le_add hLeft hRight).trans_eq (by ring)))
  have hnfull := finiteUniformMass_not_bothFullRowRank_le (A := A) (C := C) (D := C)
  have hWithin : finiteUniformMass (X × X) (fun p => BothFullRowRank p ∧ failed p) ≤ 4 * delta := by
    rw [finiteUniformMass_fullRank_pair_condition failed]
    exact (mul_le_of_le_one_left (finiteUniformMass_nonneg _ _) (finiteUniformMass_le_one _)).trans hfull
  have hcover (p : X × X) (hp : failed p) : ¬ BothFullRowRank p ∨ (BothFullRowRank p ∧ failed p) := by
    by_cases h : BothFullRowRank p
    · exact Or.inr ⟨h, hp⟩
    · exact Or.inl h
  exact (finiteUniformMass_mono hcover).trans ((finiteUniformMass_or_le _ _).trans
    ((add_le_add (hnfull.trans (add_le_add hC hC)) hWithin).trans_eq (by ring)))

variable {B : Type} [Fintype B]

/-- The expansion failure of the actual native row/kernel pairs is
bounded by the two conditioned kernel estimates and the rank failures. -/
theorem finiteUniformMass_not_nativeProductExpansionEvent_le (rho delta : ℝ)
    (hcomp : Fintype.card C + Fintype.card D = Fintype.card (Bool × B))
    (hdelta : delta ≤ 1 / 4)
    (hC : finiteUniformMass (Matrix C (Bool × B) Bit) (fun H => ¬ Function.Surjective H.mulVec) ≤ delta)
    (hD : finiteUniformMass (Matrix D (Bool × B) Bit) (fun H => ¬ Function.Surjective H.mulVec) ≤ delta)
    (hCD : finiteUniformMass (Matrix C (Bool × B) Bit × Matrix D (Bool × B) Bit)
      (fun p => ¬ Tanner.HasProductExpansion (parityCheckKernelCode p.1.mulVecLin)
        (parityCheckKernelCode p.2.mulVecLin) (rho * Fintype.card (Bool × B))) ≤ delta)
    (hDC : finiteUniformMass (Matrix D (Bool × B) Bit × Matrix C (Bool × B) Bit)
      (fun p => ¬ Tanner.HasProductExpansion (parityCheckKernelCode p.1.mulVecLin)
        (parityCheckKernelCode p.2.mulVecLin) (rho * Fintype.card (Bool × B))) ≤ delta) :
    finiteUniformMass (Matrix C (Bool × B) Bit × Matrix C (Bool × B) Bit)
      (fun p => ¬ NativeProductExpansionEvent rho p) ≤ 6 * delta :=
  finiteUniformMass_not_mixed_local_tests_le (fun U V => Tanner.HasProductExpansion U V (rho * Fintype.card (Bool × B)))
    delta hcomp hdelta hC hD hCD hDC

end

end QLDPCEncoding
