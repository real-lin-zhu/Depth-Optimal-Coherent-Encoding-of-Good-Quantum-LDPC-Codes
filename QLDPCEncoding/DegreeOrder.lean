import QLDPCEncoding.OrderedSites
import Mathlib.Logic.Equiv.Fin.Basic

namespace QLDPCEncoding.AdditiveFFT
variable {P : Type} [DecidableEq P]

def degreeRows {n : ℕ} (order : Fin n ≃ P) (i : ℕ) :
    List {a : Finset P // a.card = i} :=
  (subsets order).filterMap fun a => if h : a.card = i then some ⟨a,h⟩ else none

omit [DecidableEq P] in
theorem degreeRows_spec {n : ℕ} (order : Fin n ≃ P) (i : ℕ) :
    (degreeRows order i).Nodup ∧ ∀ a, a ∈ degreeRows order i := by
  obtain ⟨hn,ha,_⟩ := subsets_spec order
  constructor
  · apply List.Nodup.filterMap _ hn
    intro x y b hx hy
    split at hx
    · split at hy
      · cases hx
        cases hy
        rfl
      · cases hy
    · cases hx
  · rintro ⟨a,h⟩
    exact List.mem_filterMap.mpr ⟨a,ha a,by simp [h]⟩

def degreeOrder {n : ℕ} (order : Fin n ≃ P) (i : ℕ) :
    Fin (degreeRows order i).length ≃ {a : Finset P // a.card = i} where
  toFun := (degreeRows order i).get
  invFun a := ⟨_,List.idxOf_lt_length_iff.mpr ((degreeRows_spec order i).2 a)⟩
  left_inv j := Fin.ext (List.get_idxOf (degreeRows_spec order i).1 j)
  right_inv _ := List.getElem_idxOf _

def withoutIndex : {n : ℕ} → (e : Fin n ≃ P) → (x : P) →
    Fin (n-1) ≃ {y : P // y ≠ x}
  | 0, e, x => Fin.elim0 (e.symm x)
  | n+1, e, x => (finSuccAboveEquiv (e.symm x)).trans
      (e.subtypeEquiv (by intro y; simp [Equiv.eq_symm_apply]))

end QLDPCEncoding.AdditiveFFT
