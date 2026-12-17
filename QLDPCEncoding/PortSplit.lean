import QLDPCEncoding.BinaryRead
import QLDPCEncoding.CoefficientScan
import QLDPCEncoding.KernelNumbering
import QLDPCEncoding.BinaryAddresses

namespace QLDPCEncoding.BinaryAddress
open TailEvaluation AdditiveFFT AddressOps.Edge

theorem digitsCat (m w i j : ℕ) (hj : j < 2^m) :
    digits (m+w) (j+2^m*i) = digits m j ++ digits w i := by
  induction m generalizing j with
  | zero =>
    rw [pow_zero] at hj
    simp [show j = 0 by omega,digits]
  | succ m ih =>
    rw [pow_succ] at hj
    rw [Nat.succ_add,pow_succ,show 2^m*2*i = 2*(2^m*i) by ring,digits,digits]
    rw [show (j+2*(2^m*i))%2 = j%2 by omega,
      show (j+2*(2^m*i))/2 = j/2+2^m*i by omega,ih _ (by omega)]
    rfl

theorem maskWord {m : ℕ} (j : Fin (2^m)) :
    Multiplicative.ofAdd (unpack m (digits m j.val)) =
      maskOrder m (maskEnum (Equiv.refl _) j) := by
  rw [unpack_digits]
  apply congrArg Multiplicative.ofAdd
  funext i
  change finFunctionFinEquiv.symm j i =
    if i ∈ (Finset.univ.filter fun a => finFunctionFinEquiv.symm j a = 1).map
      (Equiv.refl _).toEmbedding then 1 else 0
  simp
  split <;> omega

variable {m a : ℕ} {U : Type} (o : Fin a ≃ U)

def readPort (m w : ℕ) (bs : List Bool) : Counted (Option (U × Binary m)) :=
  let top := readAt (w-m) (bs.drop m) ((List.finRange a).map o)
  let lo := Multiplicative.ofAdd (unpack m (bs.take m))
  ⟨top.value.map (fun t => (t,lo)),top.work+2*m+m*(m+2)+a*(w+1)+1⟩

theorem readPort_spec (w : ℕ) (hw : m ≤ w) (ha : a ≤ 2^(w-m))
    (i : Fin a) (j : Fin (2^m)) :
    let z := readPort o m w (digits w (finProdFinEquiv (i,j)).val)
    z.value = some (o i,maskOrder m (maskEnum (Equiv.refl _) j)) ∧
      z.work ≤ w+1+a*(6*w+6)+2*m+m*(m+2)+a*(w+1)+1 := by
  have hcat : digits w (finProdFinEquiv (i,j)).val =
      digits m j.val ++ digits (w-m) i.val := by
    have hh := digitsCat m (w-m) i.val j.val j.isLt
    rw [Nat.add_sub_of_le hw] at hh
    exact hh
  have hl : ((List.finRange a).map o).length = a := by simp
  obtain ⟨he,hb⟩ := readAt_spec (w-m) ((List.finRange a).map o) i.val
    (hl.symm ▸ i.isLt) (hl.symm ▸ ha)
  rw [hl] at hb
  simp only [List.getElem_map,List.getElem_finRange] at he
  have hd := digitLength m j.val
  have ht : (digits m j.val ++ digits (w-m) i.val).take m = digits m j.val :=
    by simpa only [hd] using List.take_left (l₁ := digits m j.val) (l₂ := digits (w-m) i.val)
  have hu : (digits m j.val ++ digits (w-m) i.val).drop m = digits (w-m) i.val :=
    by simpa only [hd] using List.drop_left (l₁ := digits m j.val) (l₂ := digits (w-m) i.val)
  simp only [readPort,hcat,ht,hu,he,maskWord,Option.map_some]
  refine ⟨rfl,?_⟩
  have := Nat.mul_le_mul_left a (show 6*(w-m)+6 ≤ 6*w+6 by omega)
  omega

end QLDPCEncoding.BinaryAddress
