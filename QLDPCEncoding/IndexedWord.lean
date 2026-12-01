import QLDPCEncoding.Algebra
import Mathlib.Logic.Function.Basic

/-!
# Adding an update at specified word coordinates

The updater reads and writes each indexed coordinate once. The theorem
identifies the result with vector addition when all affected coordinates
are supplied.
-/

namespace QLDPCEncoding

variable {I : Type*} [DecidableEq I]

def indexedWordAdd (delta : Bits I) : List I → Bits I → Bits I
  | [], current => current
  | i :: tail, current => indexedWordAdd delta tail (Function.update current i (current i + delta i))

theorem indexedWordAdd_apply (delta : Bits I) (address : List I) (haddress : address.Nodup)
    (current : Bits I) (p : I) :
    indexedWordAdd delta address current p = if p ∈ address then current p + delta p else current p := by
  induction address generalizing current with
  | nil => simp [indexedWordAdd]
  | cons i tail ih =>
    obtain ⟨hn, ht⟩ := List.nodup_cons.mp haddress
    rw [indexedWordAdd, ih ht]
    by_cases h : p = i
    · subst p
      simp [hn]
    · simp [h]

theorem indexedWordAdd_eq_add (delta : Bits I) (address : List I) (haddress : address.Nodup)
    (current : Bits I) (hdelta : ∀ p ∉ address, delta p = 0) : indexedWordAdd delta address current = current + delta := by
  funext p
  rw [indexedWordAdd_apply _ _ haddress]
  by_cases h : p ∈ address
  · simp [h]
  · simp [h, hdelta p h]

end QLDPCEncoding
