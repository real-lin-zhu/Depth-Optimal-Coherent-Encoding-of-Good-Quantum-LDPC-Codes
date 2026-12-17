import QLDPCEncoding.PathOrder

namespace QLDPCEncoding.AdditiveFFT.BinaryField

variable {s : ℕ}

def pathIndex : (l : List (Coordinates s)) → Path (fieldList l) → ℕ
  | [], _ => 0
  | _::l, p => (if p.1 then 2^l.length else 0) + pathIndex l p.2

theorem pathIndex_eq (l : List (Coordinates s)) (p : Path (fieldList l)) :
    pathIndex l p = rank (fieldList l) p := by
  induction l with
  | nil => rfl
  | cons b l ih =>
    change Bool × Path (fieldList l) at p
    change (if p.1 then 2^l.length else 0) + pathIndex l p.2 =
      (if p.1 then 2^(fieldList l).length else 0) + rank (fieldList l) p.2
    rw [ih,show (fieldList l).length = l.length by simp [fieldList]]

def pathOrder (l : List (Coordinates s)) : Fin (2^l.length) ≃ Path (fieldList l) where
  toFun i := pathAt l i.val
  invFun p := ⟨pathIndex l p,by
    rw [pathIndex_eq]
    simpa only [fieldList,List.length_map] using rankBound (fieldList l) p⟩
  left_inv i := Fin.ext ((pathIndex_eq _ _).trans (pathAt_rank l _ i.isLt))
  right_inv p := by
    apply rankInjective
    have h : pathIndex l p < 2^l.length := by
      rw [pathIndex_eq]
      simpa only [fieldList,List.length_map] using rankBound (fieldList l) p
    exact (pathAt_rank l _ h).trans (pathIndex_eq l p)

def lowOrder (l : List (Coordinates s)) (r : ℕ) :
    Fin (min r (2^l.length)) ≃ {p : Path (fieldList l) // rank (fieldList l) p < r} where
  toFun i := ⟨pathAt l i.val,by
    obtain ⟨h,k⟩ := lt_min_iff.mp i.isLt
    rw [pathAt_rank l _ k]
    exact h⟩
  invFun p := ⟨pathIndex l p.val,lt_min ((pathIndex_eq _ _).trans_lt p.property)
    ((pathOrder l).symm p.val).isLt⟩
  left_inv i := Fin.ext ((pathIndex_eq _ _).trans (pathAt_rank l _ (lt_min_iff.mp i.isLt).2))
  right_inv p := Subtype.ext ((pathOrder l).apply_symm_apply p.val)

def slotOrder (l : List (Coordinates s)) (r b : ℕ) :
    Fin (b * (min r (2^l.length)*s)) ≃ Slot (Fin b) (fieldList l) r (Fin s) :=
  finProdFinEquiv.symm.trans ((Equiv.refl _).prodCongr
    (finProdFinEquiv.symm.trans ((lowOrder l r).prodCongr (Equiv.refl _))))

def arrayOrder (l : List (Coordinates s)) (b : ℕ) :
    Fin (b * (2^l.length*s)) ≃ ArrayWire (Fin b) (fieldList l) (Fin s) :=
  finProdFinEquiv.symm.trans ((Equiv.refl _).prodCongr
    (finProdFinEquiv.symm.trans ((pathOrder l).prodCongr (Equiv.refl _))))

end QLDPCEncoding.AdditiveFFT.BinaryField
