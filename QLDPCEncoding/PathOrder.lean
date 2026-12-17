import QLDPCEncoding.FieldLayers
import QLDPCEncoding.RowInterpolation

namespace QLDPCEncoding.AdditiveFFT.BinaryField
variable {s : ℕ}

/-- Visit the low half of the transform before the high half. -/
def pathAt : (l : List (Coordinates s)) → ℕ → Path (fieldList l)
  | [], _ => ()
  | _::l, i =>
    (decide (2^l.length ≤ i),pathAt l (if i < 2^l.length then i else i-2^l.length))

theorem pathAt_rank (l : List (Coordinates s)) (i : ℕ) (hi : i < 2^l.length) :
    rank (fieldList l) (pathAt l i) = i := by
  induction l generalizing i with
  | nil =>
    change 0 = i
    simp at hi
    omega
  | cons b l ih =>
    rw [List.length_cons,pow_succ] at hi
    by_cases h : i < 2^l.length
    · rw [pathAt,if_pos h,decide_eq_false (Nat.not_le.mpr h)]
      change (if false then 2^(fieldList l).length else 0) + rank (fieldList l) (pathAt l i) = i
      simp [ih i h]
    · rw [pathAt,if_neg h,decide_eq_true (Nat.le_of_not_lt h)]
      change (if true then 2^(fieldList l).length else 0) +
        rank (fieldList l) (pathAt l (i-2^l.length)) = i
      rw [ih _ (by omega),if_pos rfl,show (fieldList l).length = l.length by simp [fieldList]]
      omega

def nodePath {u : ℕ} {U : Type} (order : Fin u ≃ U) (h : u ≤ 2^s) :
    U ↪ Path (fieldList (standard s)) :=
  ⟨fun x => pathAt (standard s) (order.symm x).val,by
    have hi (x : U) : (order.symm x).val < 2^(standard s).length := by
      simpa [standard] using (order.symm x).isLt.trans_le h
    intro x y he
    have eq := congrArg (rank (fieldList (standard s))) he
    rw [pathAt_rank _ _ (hi x),pathAt_rank _ _ (hi y)] at eq
    exact order.symm.injective (Fin.ext eq)⟩

end QLDPCEncoding.AdditiveFFT.BinaryField
