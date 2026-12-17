import QLDPCEncoding.SuffixCircuit

namespace QLDPCEncoding.AdditiveFFT.Suffix

variable {R T U : Type} [DecidableEq R] [DecidableEq U] {m n : ℕ}
    (rows : Fin m ≃ R) (cols : Fin n ≃ T) (a : R → U) (S : Finset U)

/-- Preserve parent row order and discard rows omitted by interpolation. -/
def residualRows : List {i : R // a i ∉ S} :=
  ((List.finRange m).map rows).filterMap fun i =>
    if h : a i ∉ S then some ⟨i,h⟩ else none

omit [DecidableEq R] in
theorem residualRows_spec :
    (residualRows rows a S).Nodup ∧ ∀ i, i ∈ residualRows rows a S := by
  constructor
  · apply List.Nodup.filterMap _ ((List.nodup_finRange m).map rows.injective)
    intro x y b hx hy
    split at hx
    · split at hy
      · cases hx
        cases hy
        rfl
      · cases hy
    · cases hx
  · rintro ⟨i,hi⟩
    exact List.mem_filterMap.mpr ⟨i,List.mem_map.mpr
      ⟨rows.symm i,List.mem_finRange _,rows.apply_symm_apply _⟩,by simp [hi]⟩

def residualOrder : Fin (residualRows rows a S).length ≃ {i : R // a i ∉ S} where
  toFun := (residualRows rows a S).get
  invFun i := ⟨_,List.idxOf_lt_length_iff.mpr ((residualRows_spec rows a S).2 i)⟩
  left_inv i := Fin.ext (List.get_idxOf (residualRows_spec rows a S).1 i)
  right_inv _ := List.getElem_idxOf _

/-- Shared columns precede the surviving residuals. Both directions of
the address conversion are computed from the parent orders and mask. -/
def childOrder : Fin (n + (residualRows rows a S).length) ≃ Children (T := T) a S :=
  finSumFinEquiv.symm.trans (cols.sumCongr (residualOrder rows a S))

omit [DecidableEq R] in
theorem childOrder_bound {p : ℕ} (h : n + m ≤ 2^p) :
    n + (residualRows rows a S).length ≤ 2^p := by
  apply le_trans _ h
  apply Nat.add_le_add_left
  unfold residualRows
  exact (List.length_filterMap_le _ _).trans_eq (by simp)

end QLDPCEncoding.AdditiveFFT.Suffix
