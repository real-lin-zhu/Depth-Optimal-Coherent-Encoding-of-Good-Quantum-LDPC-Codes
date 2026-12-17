import QLDPCEncoding.ProjectedTerms
import QLDPCEncoding.QuotientPeriod

namespace QLDPCEncoding.AddressBlocks
noncomputable section
open DegreeCorrection
variable {G H K I : Type} [Group G] [Group H] [Group K] [Fintype K]
    [Fintype I] [DecidableEq I] [Fintype H] [DecidableEq H]

variable (p : G →* H) (f : H × K ≃ G) (hp : ∀ x, p (f x) = x.1)

include hp in
theorem quotientPower (M : (Matrix I I (MonoidAlgebra Bit G))ˣ)
    (n : ℕ) (hn : (descend p M).val ^ n = 1) :
    reduce (I × H) K (block (rows I f) M.val) ^ n = 1 := by
  let B := reduce (I × H) K (block (rows I f) M.val)
  let N := (descend p M).val
  have he : B.mulVecLin = regularLine N := reduced p f hp M.val
  have hh (k : ℕ) : (B^k).mulVecLin = regularLine (N^k) := by
    induction k with
    | zero => rw [pow_zero,pow_zero,Matrix.mulVecLin_one,regularLine_one]
    | succ k ih =>
      rw [pow_succ',pow_succ',Matrix.mulVecLin_mul,regularLine_mul,he,ih]
  change N^n = 1 at hn
  have h := hh n
  rw [hn,regularLine_one,← Matrix.mulVecLin_one] at h
  exact Matrix.toLin'.injective h

theorem periodAt {bound : ℕ} (seed : SeedPeriods H bound)
    (N : (Matrix I I (MonoidAlgebra Bit H))ˣ) (hu : reduce I H N.val = 1) :
    N.val ^ (2 ^ Nat.log 2 bound : ℕ) = 1 := by
  obtain ⟨j,hj,h⟩ := seed I
  have hl := Nat.log_monotone (b := 2) hj
  rw [Nat.log_pow (by decide : 1 < 2)] at hl
  obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le hl
  rw [hd,pow_add,pow_mul,h N.val hu,one_pow]

end
end QLDPCEncoding.AddressBlocks
