import QLDPCEncoding.NumberedMap
import QLDPCEncoding.SuffixListing

namespace QLDPCEncoding.AdditiveFFT.Suffix
open RowMap
set_option synthInstance.maxSize 4096

variable {R T U : Type} [Fintype R] [Fintype T] [DecidableEq U] [DecidableEq R] [DecidableEq T]
    {m n k p : ℕ} (rows : Fin m ≃ R) (cols : Fin n ≃ T) (a : R → U)
    (S : Finset U) (out : Fin k ≃ Children (T := T) a S) (hm : m ≤ 2^p) (hk : k ≤ 2^p)

/-- The input matrix is in row and shared-slot order. Every parent row has
a wire at this stage, including padded rows with value zero. -/
def coefficientLayers (M : Matrix (Fin m) (Fin n) Bit) :=
  mapLayers rows out hm hk
    (readMatrix rows cols a S (tables M (flags rows a S)).value)

theorem mapBudget {m k p : ℕ} (hm : m ≤ 2^p) (hk : k ≤ 2^p) :
    2 * copyCost m p + 2*(k*m) + copyCost k p ≤ (12*p+12)*(2^p)^2 := by
  unfold copyCost
  calc
    _ ≤ 2 * (2^p * (2*(p*2^p)+1)) + 2*(2^p*2^p) + 2^p*(2*(p*2^p)+1) := by gcongr
    _ ≤ _ := by
      have ht : 1 ≤ (2:ℕ)^p := Nat.one_le_two_pow
      have hu : 2^p ≤ (2^p)^2 := by simpa using Nat.pow_le_pow_right ht (show 1 ≤ 2 by decide)
      nlinarith [Nat.zero_le (p*(2^p)^2)]

variable (C : Bits T →ₗ[Bit] Bits R)

theorem coefficientCircuit :
    let F := childrenMap a S C (sharedMap a C rows cols S)
    let L := coefficientLayers rows cols a S out hm hk (orderedMatrix rows cols C)
    CNOT.ValidLayers L ∧
    (∀ x y, CNOT.run L.flatten (additionWord x y 0) = additionWord x (y + F x) 0) ∧
    L.length = 6*p+5 ∧ L.flatten.length ≤ (12*p+12)*(2^p)^2 ∧
    Fintype.card (LocalWork R (Children (T := T) a S) p p) ≤ 4*(2^p)^2 := by
  intro F L
  let M := readMatrix rows cols a S (tables (orderedMatrix rows cols C) (flags rows a S)).value
  have h : M.mulVecLin = F := by
    unfold M
    rw [tables_correct,← Matrix.toLin'_apply',Matrix.toLin'_toMatrix']
  let D := numberedMap rows out hm hk M
  obtain ⟨d,g⟩ := numberedMap_cost rows out hm hk M
  refine ⟨D.valid,?_,d.trans (by omega),g.trans ?_,?_⟩
  · intro x y
    rw [← h]
    exact D.run x y
  · exact mapBudget hm hk
  · have hR : Fintype.card R = m := (Fintype.card_congr rows.symm).trans (Fintype.card_fin _)
    have hO : Fintype.card (Children (T := T) a S) = k :=
      (Fintype.card_congr out.symm).trans (Fintype.card_fin _)
    simp only [LocalWork,Fintype.card_sum,Fintype.card_prod,Fintype.card_empty,
      Fintype.card_finset,Fintype.card_fin,hR,hO,mul_zero,zero_add,add_zero]
    nlinarith [Nat.mul_le_mul_right (2^p) hm,Nat.mul_le_mul_right (2^p) hk]

end QLDPCEncoding.AdditiveFFT.Suffix
