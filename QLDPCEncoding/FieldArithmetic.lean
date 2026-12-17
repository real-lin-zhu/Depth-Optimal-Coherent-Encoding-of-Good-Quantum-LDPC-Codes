import QLDPCEncoding.FieldCoordinates

namespace QLDPCEncoding.AdditiveFFT.BinaryField
open Polynomial
variable {s : ℕ}

def shiftColumn (u : Word s) (i : Fin s) : Bits (Fin s) :=
  if h : i.val+1 < s then Pi.single (⟨i.val+1,h⟩ : Fin s) 1
  else fun j => if j ∈ u then 1 else 0

def shift (u : Word s) (v : Bits (Fin s)) : Bits (Fin s) :=
  fun j => ∑ i, v i * shiftColumn u i j

/-- Materialize the successive multiples of the input by the root. -/
def powers (u : Word s) (v : Bits (Fin s)) : ℕ → Bits (Fin s)
  | 0 => v
  | i+1 =>
    let t := Vector.ofFn (shift u (powers u v i))
    fun j => t[j.val]

def multiply (u : Word s) (v w : Bits (Fin s)) : Bits (Fin s) :=
  fun j => ∑ i : Fin s, w i * powers u v i.val j

noncomputable section

def alpha (s : ℕ) := AdjoinRoot.root (candidate (modulus s))


theorem expand (v : Bits (Fin s)) :
    (powerCoordinates s).symm v = ∑ i, v i • alpha s ^ (i.val : ℕ) := by
  rw [powerCoordinates,Module.Basis.equivFun_symm_apply]
  apply Finset.sum_congr rfl
  intro i _
  rw [Module.Basis.reindex_apply]
  exact congrArg (fun x : Extension s => v i • x)
    ((AdjoinRoot.powerBasis' (monic (modulus s))).basis_eq_pow
      ((finCongr (degree (modulus s))).symm i))

theorem root_relation :
    (powerCoordinates s).symm (fun j => if j ∈ modulus s then 1 else 0) = alpha s ^ s := by
  rw [expand]
  simp only [ite_smul,one_smul,zero_smul,← Finset.sum_filter]
  have h := AdjoinRoot.mk_self (f := candidate (modulus s))
  have he : alpha s ^ s + ∑ i ∈ modulus s, alpha s ^ i.val = 0 := by
    change AdjoinRoot.mk (candidate (modulus s)) (X^s + decode (modulus s)) = 0 at h
    rw [map_add,map_pow,AdjoinRoot.mk_X,decode,map_sum] at h
    simpa only [alpha,map_pow,AdjoinRoot.mk_X] using h
  rw [Finset.filter_mem_eq_inter,Finset.univ_inter]
  have hz : ∀ x : Extension s, x+x = 0 := by
    intro x
    simpa using (add_smul (1 : Bit) 1 x).symm.trans
      (by rw [show (1:Bit)+1 = 0 by decide,zero_smul])
  exact add_left_cancel (he.trans (hz _).symm)

theorem shiftColumn_eq (i : Fin s) :
    (powerCoordinates s).symm (shiftColumn (modulus s) i) = alpha s ^ i.val * alpha s := by
  rw [← pow_succ,shiftColumn]
  split
  · rw [expand,Finset.sum_eq_single (⟨i.val+1,by assumption⟩ : Fin s)]
    · simp
    · intro k _ hk
      simp [Pi.single_eq_of_ne hk]
    · simp
  · rw [root_relation,show i.val+1 = s by omega]

theorem shift_eq (v : Bits (Fin s)) :
    (powerCoordinates s).symm (shift (modulus s) v) = (powerCoordinates s).symm v * alpha s := by
  have h : shift (modulus s) v = ∑ i, v i • shiftColumn (modulus s) i := by
    ext j
    simp [shift,Finset.sum_apply]
  rw [h,map_sum,expand v,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_smul,shiftColumn_eq,smul_mul_assoc]

theorem powers_eq (v : Bits (Fin s)) (k : ℕ) :
    (powerCoordinates s).symm (powers (modulus s) v k) = (powerCoordinates s).symm v * alpha s ^ k := by
  induction k with
  | zero => simp [powers]
  | succ k ih =>
    have he : powers (modulus s) v (k+1) = shift (modulus s) (powers (modulus s) v k) := by
      funext j; simp [powers]
    rw [he,shift_eq,ih,mul_assoc,pow_succ]

theorem multiply_eq (v w : Bits (Fin s)) :
    (powerCoordinates s).symm (multiply (modulus s) v w) = (powerCoordinates s).symm v * (powerCoordinates s).symm w := by
  have h : multiply (modulus s) v w = ∑ i : Fin s, w i • powers (modulus s) v i.val := by
    ext j
    simp [multiply,Finset.sum_apply]
  rw [h,map_sum,expand w,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_smul,powers_eq,mul_smul_comm]

end
end QLDPCEncoding.AdditiveFFT.BinaryField
