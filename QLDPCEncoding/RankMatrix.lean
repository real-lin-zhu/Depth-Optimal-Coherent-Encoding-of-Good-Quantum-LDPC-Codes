import QLDPCEncoding.RankMix

namespace QLDPCEncoding.TailEvaluation
open AdditiveFFT Finset Polynomial
variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  (E : Finset (Finset I)) (v : Fin (Fintype.card I) ≃ I)
  (M : J → J → Bits (Finset I))

def rankTable (x : Bits (Finset I)) (a b : Rank I) : Bits (Finset I) :=
  CNOT.run (prefixLayers v).flatten (fun t => if a.val + t.card = b.val then x t else 0)

def rankMatrix (s : E) : Matrix (J × Rank I) (J × Rank I) Bit :=
  fun b a => rankTable v (M b.1 a.1) a.2 b.2 s.val

theorem rankMatrix_spec (s : E) : (rankMatrix E v M s).mulVecLin = mix E M s := by
  apply LinearMap.ext
  intro x
  funext b
  change (∑ a, rankMatrix E v M s b a * x a) =
    ∑ i, (decode x i * ranked (M b.1 i) s.val).coeff b.2.val
  rw [Fintype.sum_prod_type]
  apply sum_congr rfl
  intro i _
  rw [decode,Finset.sum_mul,finset_sum_coeff]
  apply sum_congr rfl
  intro a _
  simp only [rankMatrix,rankTable,prefixRun,ranked,Finset.mul_sum,finset_sum_coeff,Finset.sum_mul]
  apply sum_congr rfl
  intro t _
  rw [monomial_mul_monomial,coeff_monomial]
  split <;> simp_all [mul_comm]

end QLDPCEncoding.TailEvaluation
