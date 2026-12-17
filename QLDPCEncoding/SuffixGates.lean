import QLDPCEncoding.SectionListing
import QLDPCEncoding.SuffixListing
import QLDPCEncoding.RowLinkListing

namespace QLDPCEncoding.AdditiveFFT.Suffix
open RowMap BinaryKernelElimination

variable {m n k p : ℕ} {R T U W : Type} [DecidableEq U]
    (rows : Fin m ≃ R) (cols : Fin n ≃ T)
    (assign : R → U) (S : Finset U)
    (out : Fin k ≃ Children (T := T) assign S)
    (hm : m ≤ 2^p) (hk : k ≤ 2^p)
    (place : GatePlacement (R × Finset (Fin p)) (Children (T := T) assign S × Finset (Fin p)) W)

/-- Generate the layer between the copy trees and the parity trees
directly from the ordered matrix, mask and physical placements. -/
def emit (M : Matrix (Fin m) (Fin n) Bit) : Counted (List (CNOT W)) :=
  let data := tables M (flags rows assign S)
  let mat := readMatrix rows cols assign S data.value
  let edges := orderedLinks rows out (slot rows hm) (slot out hk) mat
  ⟨edges.value.map place.gate,data.work+edges.work+edges.value.length⟩

theorem emit_work (M : Matrix (Fin m) (Fin n) Bit) :
    (emit rows cols assign S out hm hk place M).work ≤
      m*solveBudget m n + m*(m*(5*n+3)) + (2*(k*m)+(k*m)*(p+p+4)) + k*m := by
  unfold emit
  dsimp only
  refine Nat.add_le_add (Nat.add_le_add (tables_work _ _) (orderedLinks_work _ _ _ _ _)) ?_
  dsimp only [orderedLinks]
  rw [List.length_map]
  apply (List.length_filter_le _ _).trans
  rw [List.length_product,List.length_finRange,List.length_finRange]

/-- The elimination and link scan together fit the polynomial
per-mask allowance of the interval traversal. The ordered row matrix
and the two address orders are inputs to this part of the algorithm. -/
theorem emit_polynomial {L d : ℕ} (hd : 4 ≤ d) (hl : L = Nat.clog 2 (d+2))
    (hp : p = 10*L+1) (hn : n ≤ 2^p) (M : Matrix (Fin m) (Fin n) Bit) :
    (emit rows cols assign S out hm hk place M).work ≤ d^91 := by
  let D := d^22
  have hD : 2^p+1 ≤ D := hp.symm ▸ sectionDimension hd hl
  have hv : p ≤ D := (Nat.lt_two_pow_self.le).trans (by omega)
  have h₁ : 1 ≤ D := by omega
  have h₂ : D*D ≤ D*D*D := Nat.le_mul_of_pos_right _ h₁
  have h₃ : D*D*D ≤ D*D*D*D := Nat.le_mul_of_pos_right _ h₁
  have hm' : m ≤ D := by omega
  have hn' : n ≤ D := by omega
  have hk' : k ≤ D := by omega
  apply (emit_work rows cols assign S out hm hk place M).trans
  calc
    _ ≤ 20*D^4 + D*(D*(5*D+3)) + (2*(D*D)+(D*D)*(D+D+4)) + D*D := by
      have hs := sectionBudget m n D hm' (by omega)
      gcongr
    _ ≤ 40*D^4 := by nlinarith only [h₂,h₃,Nat.zero_le (D^4)]
    _ ≤ d^91 := by
      unfold D
      rw [← pow_mul]
      change 40*d^88 ≤ d^(3+88)
      rw [pow_add]
      exact Nat.mul_le_mul_right _ ((show 40 ≤ 4^3 by decide).trans (Nat.pow_le_pow_left hd _))

variable [Fintype R] [Fintype T] [DecidableEq R] [DecidableEq T] [DecidableEq W]

theorem emit_correct (C : Bits T →ₗ[Bit] Bits R) :
    let A := sharedMap assign C rows cols S
    let mat := LinearMap.toMatrix' (childrenMap assign S C A)
    let matching := links (slot rows hm) (slot out hk) mat
    let gates := (emit rows cols assign S out hm hk place (orderedMatrix rows cols C)).value
    gates.Pairwise CNOT.Disjoint ∧ gates.length = matching.edges.card ∧
      ∀ x, CNOT.run gates x = CNOT.run (place.emit matching) x := by
  intro A mat matching gates
  have hs := tables_correct rows cols assign S C
  dsimp only [gates,emit]
  rw [hs]
  exact place.permuted_matching matching (orderedLinks_perm rows out _ _ mat)

end QLDPCEncoding.AdditiveFFT.Suffix
