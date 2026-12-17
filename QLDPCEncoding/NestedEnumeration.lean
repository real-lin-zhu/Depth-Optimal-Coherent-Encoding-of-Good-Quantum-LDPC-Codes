import QLDPCEncoding.NativeOrderedTerms
import Mathlib.Data.List.ProdSigma

namespace QLDPCEncoding.OrderedTranslationTerms
variable {X Y : Type}

theorem product_at (xs : List X) (ys : List Y) {i j : ℕ}
    (hi : i < xs.length) (hj : j < ys.length) :
    (xs ×ˢ ys)[i*ys.length+j]? = some (xs[i],ys[j]) := by
  induction xs generalizing i with
  | nil => simp at hi
  | cons x xs ih =>
    rw [List.product_cons]
    cases i with
    | zero =>
      simp only [zero_mul,zero_add,List.getElem_cons_zero]
      rw [List.getElem?_append_left (by simpa using hj),List.getElem?_map,
        List.getElem?_eq_getElem hj]
      rfl
    | succ i =>
      have h : i < xs.length := by simpa using hi
      rw [Nat.succ_mul,List.getElem?_append_right (by simp; omega),List.length_map,
        show i*ys.length+ys.length+j-ys.length = i*ys.length+j by omega]
      exact ih h

theorem enumerate_prod {a b : ℕ} (u : Fin a ≃ X) (v : Fin b ≃ Y) :
    enumerate (finProdFinEquiv.symm.trans (u.prodCongr v)) =
      (enumerate u ×ˢ enumerate v) := by
  have hu : (enumerate u).length = a := by simp [enumerate]
  have hv : (enumerate v).length = b := by simp [enumerate]
  apply List.ext_getElem
  · simp [List.length_product,enumerate]
  intro i hi hi'
  have hii : i < a*b := by simpa [enumerate] using hi
  let p : Fin a × Fin b := finProdFinEquiv.symm ⟨i,hii⟩
  have e : i = p.1.val*b+p.2.val := by
    have he : finProdFinEquiv p = ⟨i,hii⟩ := Equiv.apply_symm_apply _ _
    simpa [Nat.add_comm,Nat.mul_comm] using (congrArg Fin.val he).symm
  have hp := product_at (enumerate u) (enumerate v)
    (show p.1.val < (enumerate u).length by rw [hu]; exact p.1.isLt)
    (show p.2.val < (enumerate v).length by rw [hv]; exact p.2.isLt)
  rw [show p.1.val*(enumerate v).length+p.2.val = i by rw [hv,← e],
    List.getElem?_eq_getElem hi',Option.some.injEq] at hp
  rw [hp]
  simp only [enumerate,List.getElem_map,List.getElem_finRange]
  rfl

end QLDPCEncoding.OrderedTranslationTerms
