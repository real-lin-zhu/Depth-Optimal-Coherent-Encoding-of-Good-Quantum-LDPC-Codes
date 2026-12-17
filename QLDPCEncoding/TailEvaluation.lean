import QLDPCEncoding.Algebra
import Mathlib.Data.Finset.Interval
import Mathlib.LinearAlgebra.Lagrange

namespace QLDPCEncoding.TailEvaluation
open Finset
noncomputable section
variable {I : Type} [Fintype I] [DecidableEq I]

/-- Truncated upper subset transform on the raw addresses in D. -/
def upper (D : Finset (Finset I)) (v : Bits (Finset I)) (s : Finset I) : Bit :=
  ∑ t ∈ D, if s ⊆ t then v t else 0

omit [Fintype I] in
theorem involutive (D : Finset (Finset I))
    (hd : ∀ s ∈ D, ∀ t ∈ D, ∀ u, s ⊆ u → u ⊆ t → u ∈ D)
    (v : Bits (Finset I)) (s : Finset I) (hs : s ∈ D) :
    upper D (upper D v) s = v s := by
  have h (t : Finset I) (ht : t ∈ D) :
      (∑ u ∈ D, if s ⊆ u then (if u ⊆ t then v t else 0) else 0) =
        if t = s then v t else 0 := by
    have he : (D.filter fun u => s ⊆ u ∧ u ⊆ t) = Icc s t := by
      ext u
      simp only [mem_filter, mem_Icc]
      exact ⟨fun h => h.2, fun h => ⟨hd _ hs _ ht _ h.1 h.2,h⟩⟩
    simp only [← ite_and, ← sum_filter, he, sum_const, nsmul_eq_mul]
    by_cases hst : s ⊆ t
    · rw [card_Icc_finset hst]
      by_cases heq : t = s
      · simp [heq]
      have hp := card_lt_card (show s ⊂ t from ⟨hst, fun h => heq (Subset.antisymm h hst)⟩)
      rw [Nat.cast_pow, Nat.cast_ofNat, show (2 : Bit) = 0 by decide,
        zero_pow (by omega : t.card - s.card ≠ 0), zero_mul, if_neg heq]
    · have hne : t ≠ s := fun he => hst (he ▸ Subset.rfl)
      have hh : Icc s t = ∅ := eq_empty_iff_forall_notMem.mpr fun u hu =>
        hst ((mem_Icc.mp hu).1.trans (mem_Icc.mp hu).2)
      rw [hh, if_neg hne]
      simp
  unfold upper
  have hh (u : Finset I) : (if s ⊆ u then (∑ t ∈ D, if u ⊆ t then v t else 0) else 0) =
      ∑ t ∈ D, if s ⊆ u then (if u ⊆ t then v t else 0) else 0 := by
    by_cases hu : s ⊆ u <;> simp [hu]
  simp_rw [hh]
  rw [sum_comm, sum_congr rfl h]
  simp [hs]

theorem lowerTail (a : ℕ) (v : Bits (Finset I)) (s : Finset I) (hs : s.card < a) :
    let D := univ.filter fun t : Finset I => t.card < a
    upper D (upper D v) s = v s := by
  intro D
  apply involutive D _ v s (mem_filter.mpr ⟨mem_univ _, hs⟩)
  intro _ _ t ht u _ hut
  exact mem_filter.mpr ⟨mem_univ _, lt_of_le_of_lt (card_le_card hut) (mem_filter.mp ht).2⟩

theorem upperTail (a : ℕ) (v : Bits (Finset I)) (s : Finset I) (hs : a ≤ s.card) :
    let D := univ.filter fun t : Finset I => a ≤ t.card
    upper D (upper D v) s = v s := by
  intro D
  apply involutive D _ v s (mem_filter.mpr ⟨mem_univ _, hs⟩)
  intro t ht _ _ u htu _
  exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp ht).2.trans (card_le_card htu)⟩

/-- The high expansion is the evaluation map with complemented labels. -/
theorem complement (D : Finset (Finset I)) (v : Bits (Finset I)) (s : Finset I) :
    upper D v s = ∑ t ∈ D, if tᶜ ⊆ sᶜ then v t else 0 := by
  simp [upper, compl_le_compl_iff_le]

section Split
variable {K : Type} [Field K] [CharP K 2] (point : I → K) (f : Finset I → I → K)

/- Each symbol position is interpolated independently, even for the empty support. -/
omit [Fintype I] [CharP K 2] in
theorem interpolate (hinj : Function.Injective point) (s : Finset I) (r : ℕ) (hs : s.card ≤ r) :
    (Lagrange.interpolate s point (f s)).degree < r ∧
    ∀ i ∈ s, (Lagrange.interpolate s point (f s)).eval (point i) = f s i := by
  exact ⟨lt_of_lt_of_le (Lagrange.degree_interpolate_lt _ hinj.injOn) (by exact_mod_cast hs),
    fun _ hi => Lagrange.eval_interpolate_at_node _ hinj.injOn hi⟩

def shared (s : Finset I) (i : I) :=
  (Lagrange.interpolate s point (f s)).eval (point i)

/- The residual table for the row assigned to i omits that variable. -/
omit [Fintype I] in
theorem split (hinj : Function.Injective point) (i : I) (t : Finset I) :
    ∑ s ∈ t.powerset, f s i =
      (∑ s ∈ t.powerset, shared point f s i) +
      ∑ s ∈ (t.erase i).powerset, (f s i + shared point f s i) := by
  have h : (t.erase i).powerset = t.powerset.filter fun s => i ∉ s := by
    ext s
    simp only [mem_powerset, mem_filter]
    exact ⟨fun h => ⟨h.trans (erase_subset _ _), fun hi => notMem_erase _ _ (h hi)⟩,
      fun ⟨h,hn⟩ a ha => mem_erase.mpr ⟨fun e => hn (e ▸ ha), h ha⟩⟩
  rw [h, sum_filter, ← sum_add_distrib]
  apply sum_congr rfl
  intro s _
  have hz (x : K) : x + x = 0 := by
    rw [← two_mul, show (2 : K) = 0 by simpa using CharP.cast_eq_zero K 2, zero_mul]
  by_cases hi : i ∈ s
  · rw [if_neg (not_not.mpr hi), add_zero]
    exact ((interpolate point f hinj s _ le_rfl).2 i hi).symm
  · rw [if_pos hi, add_comm (f s i), ← add_assoc, hz, zero_add]

end Split
end
end QLDPCEncoding.TailEvaluation
