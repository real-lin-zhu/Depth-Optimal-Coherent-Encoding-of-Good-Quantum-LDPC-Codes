import QLDPCEncoding.MaskCounter
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.FieldTheory.PrimitiveElement

namespace QLDPCEncoding.AdditiveFFT.BinaryField
open Polynomial TailEvaluation

abbrev Word (s : ℕ) := Finset (Fin s)
variable {s : ℕ}

def bit (u : Word s) (k : ℕ) : Bit :=
  if h : k < s then if (⟨k,h⟩ : Fin s) ∈ u then 1 else 0 else 0

noncomputable def decode (u : Word s) : Bit[X] := ∑ i ∈ u, X^i.val

theorem coeff_decode (u : Word s) (k : ℕ) : (decode u).coeff k = bit u k := by
  unfold decode
  rw [finsetSum_coeff]
  simp only [coeff_X_pow]
  by_cases h : k < s
  · simp_rw [show ∀ i : Fin s, (k = i.val) = ((⟨k,h⟩ : Fin s) = i) from
      fun i => propext ⟨fun h => Fin.ext h,fun e => congrArg Fin.val e⟩]
    simp [bit,h]
  · rw [Finset.sum_eq_zero]
    · simp [bit,h]
    · intro i _
      exact if_neg (by omega)

theorem decode_lt (hs : 0 < s) (u : Word s) : (decode u).natDegree < s := by
  have h : (decode u).natDegree ≤ s-1 := by
    rw [natDegree_le_iff_coeff_eq_zero]
    intro k hk
    rw [coeff_decode,bit,dif_neg (by omega)]
  omega

noncomputable def pack (s : ℕ) (p : Bit[X]) : Word s :=
  Finset.univ.filter fun j => p.coeff j.val = 1

theorem coeff_pack (p : Bit[X]) {k : ℕ} (h : k < s) :
    (decode (pack s p)).coeff k = p.coeff k := by
  rw [coeff_decode,bit,dif_pos h]
  simp only [pack,Finset.mem_filter,Finset.mem_univ,true_and]
  exact (show ∀ x : Bit, (if x = 1 then 1 else 0) = x by decide) _

theorem decode_pack {p : Bit[X]} (h : p.natDegree < s) : decode (pack s p) = p := by
  ext k
  by_cases hk : k < s
  · exact coeff_pack p hk
  rw [coeff_decode,bit,dif_neg hk,coeff_eq_zero_of_natDegree_lt (by omega)]

noncomputable def candidate (u : Word s) : Bit[X] := X^s + decode u

theorem degree (u : Word s) : (candidate u).natDegree = s := by
  apply natDegree_eq_of_le_of_coeff_ne_zero
  · rw [natDegree_le_iff_coeff_eq_zero]
    intro k hk
    simp [candidate,coeff_X_pow,coeff_decode,bit,hk.ne',not_lt.mpr hk.le]
  · simp [candidate,coeff_decode,bit]

theorem monic (u : Word s) : (candidate u).Monic := by
  rw [Monic,leadingCoeff,degree]
  simp [candidate,coeff_decode,bit]

theorem pack_monic {p : Bit[X]} (hp : p.Monic) (hd : p.natDegree = s) :
    candidate (pack s p) = p := by
  ext k
  rw [candidate,coeff_add,coeff_X_pow]
  rcases lt_trichotomy k s with h|rfl|h
  · rw [if_neg h.ne,zero_add,coeff_pack p h]
  · simp [coeff_decode,bit,← hd,hp.coeff_natDegree]
  · rw [if_neg h.ne',coeff_decode,bit,dif_neg (by omega),
      coeff_eq_zero_of_natDegree_lt (by omega),zero_add]

end QLDPCEncoding.AdditiveFFT.BinaryField
