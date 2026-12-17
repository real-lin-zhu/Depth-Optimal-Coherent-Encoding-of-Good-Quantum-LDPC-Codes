import QLDPCEncoding.PeeledNode

namespace QLDPCEncoding.AdditiveFFT
section
open Finset

variable {X Y : Type} (e : X ≃ Y) (k : ℕ)

def renameSet : Finset X ≃ Finset Y where
  toFun s := s.map e.toEmbedding
  invFun t := t.map e.symm.toEmbedding
  left_inv s := by ext x; simp
  right_inv t := by ext y; simp

def renameActive : Active X k ≃ Active Y k :=
  (renameSet e).subtypeEquiv fun s => by simp [renameSet]

theorem renameEval (x : Bits (Active Y k)) :
    eval X k (x ∘ renameActive e k) = eval Y k x ∘ renameSet e := by
  funext s
  rw [Function.comp_apply,evalFull,evalFull]
  change _ = ∑ t ∈ (s.map e.toEmbedding).powerset, fullCoeffs k x t
  rw [mappedSubsets,sum_map]
  apply sum_congr rfl
  intro t _
  change _ = fullCoeffs k x (t.map e.toEmbedding)
  by_cases h : t.card ≤ k
  · rw [fullCoeffs,dif_pos h,fullCoeffs,dif_pos (by simpa using h)]
    rfl
  · rw [fullCoeffs,dif_neg h,fullCoeffs,dif_neg (by simpa using h)]

end
end QLDPCEncoding.AdditiveFFT
